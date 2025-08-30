import java.io.*;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.security.MessageDigest;
import java.util.*;

/**
 * Shamir Secret Sharing — Recovery & Wrong-share Detection
 *
 * Usage:
 *   javac ShamirSecretSharingRecovery.java
 *   java ShamirSecretSharingRecovery input.json
 *   or: cat input.json | java ShamirSecretSharingRecovery
 */
public class ShamirSecretSharingRecovery {

    // Rational number with BigInteger numerator/denominator in lowest terms
    static class Rational {
        final BigInteger num;
        final BigInteger den; // always positive

        Rational(BigInteger n, BigInteger d) {
            if (d.signum() == 0) throw new ArithmeticException("zero denominator");
            if (d.signum() < 0) {
                n = n.negate();
                d = d.negate();
            }
            BigInteger g = n.gcd(d);
            if (!g.equals(BigInteger.ONE)) {
                n = n.divide(g);
                d = d.divide(g);
            }
            this.num = n;
            this.den = d;
        }

        static Rational of(BigInteger v) { return new Rational(v, BigInteger.ONE); }
        static Rational zero() { return new Rational(BigInteger.ZERO, BigInteger.ONE); }

        Rational add(Rational o) {
            BigInteger n = this.num.multiply(o.den).add(o.num.multiply(this.den));
            BigInteger d = this.den.multiply(o.den);
            return new Rational(n, d);
        }

        Rational sub(Rational o) {
            BigInteger n = this.num.multiply(o.den).subtract(o.num.multiply(this.den));
            BigInteger d = this.den.multiply(o.den);
            return new Rational(n, d);
        }

        Rational mul(Rational o) {
            return new Rational(this.num.multiply(o.num), this.den.multiply(o.den));
        }

        Rational div(Rational o) {
            if (o.num.equals(BigInteger.ZERO)) throw new ArithmeticException("divide by zero");
            return new Rational(this.num.multiply(o.den), this.den.multiply(o.num));
        }

        boolean equalsExact(Rational o) {
            return this.num.equals(o.num) && this.den.equals(o.den);
        }

        @Override public String toString() {
            if (den.equals(BigInteger.ONE)) return num.toString();
            else return num.toString() + "/" + den.toString();
        }
    }

    static class Share {
        final BigInteger x;
        final BigInteger y;
        final String rawValue;
        final String baseStr;
        Share(BigInteger x, BigInteger y, String baseStr, String rawValue) {
            this.x = x; this.y = y; this.baseStr = baseStr; this.rawValue = rawValue;
        }
    }

    // Parse keys.n and keys.k from a simple "keys": { "n": 4, "k": 3 } block
    static Map<String, String> parseKeys(String s, String name) {
        Map<String,String> m = new LinkedHashMap<>();
        int start = s.indexOf("\"" + name + "\"");
        if (start < 0) return m;
        int brace = s.indexOf('{', start);
        if (brace < 0) return m;
        int depth = 0; int i = brace;
        for (; i < s.length(); ++i) {
            char c = s.charAt(i);
            if (c == '{') depth++;
            if (c == '}') { depth--; if (depth == 0) break; }
        }
        if (i <= brace) return m;
        String block = s.substring(brace+1, i);
        java.util.regex.Pattern p = java.util.regex.Pattern.compile("\"(n|k)\"\\s*:\\s*(\\d+)");
        java.util.regex.Matcher mm = p.matcher(block);
        while (mm.find()) {
            m.put(mm.group(1), mm.group(2));
        }
        return m;
    }

    // Parse share entries of the form: "1": { "base": "10", "value": "4" }
    static List<Share> parseShares(String s) {
        List<Share> shares = new ArrayList<>();
        // note the doubled backslashes for Java string literal regex
        java.util.regex.Pattern p = java.util.regex.Pattern.compile(
            "\"(\\d+)\"\\s*:\\s*\\{\\s*\"base\"\\s*:\\s*\"([^\\\"]+)\"\\s*,\\s*\"value\"\\s*:\\s*\"([^\\\"]+)\"\\s*\\}"
        );
        java.util.regex.Matcher m = p.matcher(s);
        while (m.find()) {
            String key = m.group(1);
            String baseStr = m.group(2);
            String valStr = m.group(3);
            int base = Integer.parseInt(baseStr);
            BigInteger y = new BigInteger(valStr, base);
            BigInteger x = new BigInteger(key);
            shares.add(new Share(x, y, baseStr, valStr));
        }
        return shares;
    }

    // Evaluate Lagrange interpolation (exact rational) at xEval using given points
    static Rational evaluateAt(BigInteger xEval, List<Share> points) {
        Rational result = Rational.zero();
        for (int i = 0; i < points.size(); ++i) {
            Share pi = points.get(i);
            Rational term = Rational.of(pi.y);
            Rational li = Rational.of(BigInteger.ONE);
            for (int j = 0; j < points.size(); ++j) if (j != i) {
                Share pj = points.get(j);
                Rational num = new Rational(xEval.subtract(pj.x), BigInteger.ONE);
                Rational den = new Rational(pi.x.subtract(pj.x), BigInteger.ONE);
                li = li.mul(num.div(den));
            }
            term = term.mul(li);
            result = result.add(term);
        }
        return result;
    }

    // combinations of indices [0..n-1] choose k
    static void combine(int n, int k, int start, List<Integer> cur, List<List<Integer>> out) {
        if (cur.size() == k) { out.add(new ArrayList<>(cur)); return; }
        for (int i = start; i <= n - (k - cur.size()); ++i) {
            cur.add(i);
            combine(n, k, i+1, cur, out);
            cur.remove(cur.size()-1);
        }
    }

    static String sha256Hex(String s) throws Exception {
        MessageDigest md = MessageDigest.getInstance("SHA-256");
        byte[] b = md.digest(s.getBytes(StandardCharsets.UTF_8));
        StringBuilder sb = new StringBuilder();
        for (byte by : b) sb.append(String.format("%02x", by));
        return sb.toString();
    }

    public static void main(String[] args) throws Exception {
        String input;
        if (args.length >= 1) {
            input = new String(Files.readAllBytes(Paths.get(args[0])), StandardCharsets.UTF_8);
        } else {
            StringBuilder sb = new StringBuilder();
            BufferedReader br = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
            String line;
            while ((line = br.readLine()) != null) { sb.append(line).append('\n'); }
            input = sb.toString();
        }

        Map<String,String> keyvals = parseKeys(input, "keys");
        int n = 0, k = 0;
        if (keyvals.containsKey("n")) n = Integer.parseInt(keyvals.get("n"));
        if (keyvals.containsKey("k")) k = Integer.parseInt(keyvals.get("k"));
        List<Share> shares = parseShares(input);
        if (n == 0) n = shares.size();

        System.out.println("Parsed shares (x -> y as decimal):");
        for (Share sh : shares) {
            System.out.println("  x=" + sh.x + ", base=" + sh.baseStr + ", rawValue='" + sh.rawValue + "' -> y(dec)=" + sh.y);
        }
        System.out.println("n="+n+" k="+k);

        System.out.println("\nShare hashes (SHA-256 of provided value string):");
        for (int i = 0; i < shares.size(); ++i) {
            System.out.println("  id=" + shares.get(i).x + " -> " + sha256Hex(shares.get(i).rawValue));
        }

        List<List<Integer>> combs = new ArrayList<>();
        combine(shares.size(), k, 0, new ArrayList<>(), combs);

        int bestSupport = -1;
        Rational bestSecret = null;
        List<Integer> bestComb = null;
        List<Rational> bestEvalAtXs = null;

        for (List<Integer> comb : combs) {
            List<Share> pts = new ArrayList<>();
            for (int idx : comb) pts.add(shares.get(idx));
            Rational secret = evaluateAt(BigInteger.ZERO, pts);
            int support = 0;
            List<Rational> evals = new ArrayList<>();
            for (Share s : shares) {
                Rational v = evaluateAt(s.x, pts);
                evals.add(v);
                if (v.equalsExact(new Rational(s.y, BigInteger.ONE))) support++;
            }
            if (support > bestSupport) {
                bestSupport = support;
                bestSecret = secret;
                bestComb = comb;
                bestEvalAtXs = evals;
            }
        }

        System.out.println("\nBest candidate polynomial supports " + bestSupport + " out of " + shares.size() + " shares.");
        System.out.println("Shares used to build it: " + bestComb);
        if (bestSecret != null) {
            System.out.println("Recovered secret f(0) = " + bestSecret + " (as rational)");
            if (bestSecret.den.equals(BigInteger.ONE)) System.out.println("Secret (integer) = " + bestSecret.num);
        } else {
            System.out.println("No candidate polynomial found (bestSecret == null).");
        }

        List<BigInteger> wrong = new ArrayList<>();
        List<BigInteger> correct = new ArrayList<>();
        if (bestEvalAtXs != null) {
            for (int i = 0; i < shares.size(); ++i) {
                Rational expected = bestEvalAtXs.get(i);
                Rational actual = new Rational(shares.get(i).y, BigInteger.ONE);
                if (!expected.equalsExact(actual)) wrong.add(shares.get(i).x); else correct.add(shares.get(i).x);
            }
        }

        System.out.println("\nCorrect share ids: " + correct);
        System.out.println("Wrong share ids: " + wrong);
        System.out.println("\nDone.");
    }
}
