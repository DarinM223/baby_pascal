extern var printDouble : (double): void;

function fibonacci(n : double) : double;
begin
    if n <= 1.0 then
        fibonacci := n
    else
        fibonacci := fibonacci(n - 1.0) + fibonacci(n - 2.0);
end

begin
    var result : double := fibonacci(9.0);
    // Should print "34.000000"
    printDouble(result);
end