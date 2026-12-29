// compiler-flags: -Znext-solver

trait Foo {}

struct Bar<T>(T);

impl<T> From<()> for Bar<T>
where
    Bar<T>: Foo,
{
    fn from(_: ()) -> Bar<T> {
        loop {}
    }
}

fn foo<T>() {
    <Bar<T> as From<()>>::from;
    //~^ ERROR: the trait bound `Bar<T>: From<()>` is not satisfied
}

fn main() {}
