import Kernel.Proofs.HighCert

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {n : Nat} {x : View} {Q : View → Prop}

theorem effectBacked (x : View) (d : Effect) (p : Addr) (h : (peek x.ram p).isSome) :
    (peek (d.apply x).ram p).isSome := by
  change (peek (d.write.ram x.ram) p).isSome
  cases d.write with
  | none => exact h
  | store a v => exact memStore_isSome x.ram a v p h

theorem directPresent (h : Cert n x Q) (p : Present x.ram) :
    Cert n x (fun y => Q y ∧ Present y.ram) := by
  induction h with
  | done q => exact .done ⟨q,p⟩
  | @issue _ u _ _ op st ip g _ ih =>
    exact .issue st ip g fun sample => ih sample fun a ha => effectBacked u (op.eval u sample) a (p a ha)

end Kernel.Proofs.Direct.ProcRecovery
