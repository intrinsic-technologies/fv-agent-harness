import Kernel.Spec.Elf

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Launch

abbrev Memory := Nat → UInt8

def store (m : Memory) (addr : Nat) (value : UInt8) : Memory :=
  fun i => if i = addr then value else m i

def overwrite (m : Memory) (base : Nat) (f : Nat → UInt8) : Nat → Memory
  | 0 => m
  | n + 1 => store (overwrite m base f n) (base + n) (f n)

def erase (m : Memory) (base len : Nat) := overwrite m base (fun _ => 0) len

end JobChannel.HTTPS.Agent.ServiceElf.Launch
