import Kernel.Proofs.HighCertTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {n j : Nat} {a b c : PlatformState} {P Q : View → Prop}

abbrev NoDev : Addr → Prop := fun _ => False

abbrev Trail (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState) : Prop :=
  HighCert.TrapResult NoDev w e a (fun _ => True) c

theorem TrapResult.then (r : HighCert.TrapResult NoDev w e a P b)
    (s : HighCert.TrapResult NoDev w e b Q c) : HighCert.TrapResult NoDev w e a Q c := by
  obtain ⟨_,_,k1,d1,c1,b1,_⟩ := r
  obtain ⟨ready,seg,k2,d2,c2,b2,rest⟩ := s
  exact ⟨ready,seg,k1.trans k2,d1.trans d2,c1.trans c2,fun p hp => b2 p (b1 p hp),rest⟩

theorem TrapResult.split (r : HighCert.TrapResult NoDev w e b Q c) :
    Trail w e b c ∧ ∃ y, Q y ∧ (view c).pc = y.pc ∧ (view c).regs = y.regs ∧
      Frame Inputs y.ram (view c).ram := by
  obtain ⟨ready,seg,k,d,ca,ba,y,q,rel,fr⟩ := r
  exact ⟨⟨ready,seg,k,d,ca,ba,y,trivial,rel,fr⟩,y,q,rel.pc,rel.regs,
    rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp⟩

theorem Trail.close (t : Trail w e a c) (q : Q (view c)) : HighCert.TrapResult NoDev w e a Q c := by
  obtain ⟨ready,seg,k,d,ca,ba,_⟩ := t
  exact ⟨ready,seg,k,d,ca,ba,view c,q,.refl _,.refl _⟩

def Untouched (t q : Addr) : Prop :=
  Inputs q ∧ (q.toNat + 96 < t.toNat ∨ t.toNat + 384 ≤ q.toNat) ∧ q.toNat < 2^32 ∧
    ¬ Window 0x629980 4096 q ∧ (q.toNat < 0x211d60 ∨ 0x222ae0 ≤ q.toNat)

structure ReadvDone (t ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = t+384
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  untouched : Frame (Untouched t) x.ram y.ram

variable {i : Fin 16} {t ret : Addr} {x : View}

end Kernel.Proofs.Direct.SlotModel.VectorIO
