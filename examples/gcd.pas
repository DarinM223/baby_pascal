extern var printInteger : (int64): void;

function gcd(a : int64, b : int64) : int64;
begin
  while b > 0 do
  begin
    // Simulated modulo: a = a % b
    while a >= b do
    begin
      a := a - b;
    end;

    // Swap a and b
    var temp : int64 := a;
    a := b;
    b := temp;
  end;
  gcd := a;
end

begin
  // The GCD of 54 and 24 is 6
  // Should print "6"
  printInteger(gcd(54, 24));
end
