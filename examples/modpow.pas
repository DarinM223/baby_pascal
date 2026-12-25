extern var printInteger64 : (int64): void;
extern var printDouble : (double): void;
extern var printChar : (char): void;

// Computes (base ^ exp) % m using modulo and logical right shift
function mod_pow(base : int64, exp : int64, m : int64) : int64;
begin
  var result : int64 := 1;
  var b : int64 := base % m;
  var e : int64 := exp;

  while e > 0 do
  begin
    // Check if the lowest bit is 1 using modulo
    if (e % 2) = 1 then
      result := (result * b) % m;

    // Square the base and reduce with modulo
    b := (b * b) % m;

    // Logical right shift by 1 (divides positive integers by 2)
    e := e >> 1;
  end;

  mod_pow := result;
end

begin
  // 1. Modular Exponentiation: (3 ^ 5) % 7 = 243 % 7 = 5
  printInteger64(mod_pow(3, 5, 7));
  printChar('\n');

  // 2. Left Shift (<<): 1 << 4 = 16
  var left_val : int64 := 1 << 4;
  printInteger64(left_val);
  printChar('\n');

  // 3. Arithmetic Right Shift (>>>): Preserves the sign bit
  // -16 >>> 2 = -4
  var neg_num : int64 := 0 - 16;
  printInteger64(neg_num >>> 2);
  printChar('\n');

  // 4. Logical Right Shift (>>): Fills vacated left bits with 0s
  // -16 >> 2 becomes a large positive 64-bit integer (4611686018427387900)
  printInteger64(neg_num >> 2);
  printChar('\n');

  // 5. Floating-Point Modulo (%): 10.5 % 3.2 = 0.9
  var f_a : double := 10.5;
  var f_b : double := 3.2;
  var f_mod : double := f_a % f_b;
  printDouble(f_mod);
  printChar('\n');
end
