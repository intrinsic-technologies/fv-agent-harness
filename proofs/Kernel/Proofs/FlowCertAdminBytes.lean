namespace Kernel.Proofs.Direct.NicAdmin
set_option autoImplicit false

def wireByte (h : Nat) (cmd : ByteArray) (i : Nat) : UInt8 :=
  if i = 0 then h.toUInt8 else if i = 1 then 0 else
    if i = 3 then cmd[3]! ||| 1 else cmd[i]!

def commandBytes (count h : Nat) (cmd : ByteArray) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin count => wireByte h cmd i.val)⟩

abbrev wire (h : Nat) (cmd : ByteArray) := commandBytes 64 h cmd

theorem wire_size (h : Nat) (cmd : ByteArray) : (wire h cmd).size = 64 :=
  Array.size_ofFn

private theorem get_tabulated {n i : Nat} (f : Fin n → UInt8) (hi : i < n) :
    (ByteArray.mk (Array.ofFn f))[i]! = f ⟨i,hi⟩ := by
  have atI : i < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact hi
  rw [getElem!_pos (ByteArray.mk (Array.ofFn f)) i atI]
  exact Array.getElem_ofFn atI

theorem wire_get (h : Nat) (cmd : ByteArray) {i count : Nat} (hi : i < count) :
    (commandBytes count h cmd)[i]! = wireByte h cmd i :=
  get_tabulated (fun j : Fin count => wireByte h cmd j.val) hi

end Kernel.Proofs.Direct.NicAdmin

namespace Kernel.Proofs.Direct.FlowCert
set_option autoImplicit false

def tabulateBytes (n : Nat) (f : Nat → UInt8) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => f i.val⟩

theorem tabulateSize (n : Nat) (f : Nat → UInt8) : (tabulateBytes n f).size = n :=
  Array.size_ofFn

theorem tabulateGet {i n : Nat} (f : Nat → UInt8) (hi : i < n) :
    (tabulateBytes n f)[i]! = f i := by
  have atI : i < (tabulateBytes n f).size := by rw [tabulateSize]; exact hi
  rw [getElem!_pos _ i atI]
  exact Array.getElem_ofFn atI

end Kernel.Proofs.Direct.FlowCert
