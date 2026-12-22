import Kernel.Proofs.UserCopyTrack
import Kernel.Proofs.NicAdminMacTrapSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {P : View → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {n m : Nat}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {Q R : View → Prop}
  {Kc Kc' : Check}

inductive TrapCodeU (P : View → Prop) (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → TrapCodeU P D J w e sig Kc 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      HighCert.Origin D J x pc op → HighCert.PublicAt w D x op →
      pc ≠ KernelLinkMap.pinned.execCloexecPc → StackCopy.RxSiteAt pc x →
      StackCopy.CopySite P x →
      (∀ {k a c o}, HighCert.TrapWitness D J w e sig k a c o x pc op → Kc k a c o) →
      x.pc = pc → op.guard x →
      (∀ sample, HighCert.Journal J (op.eval x sample).write →
        TrapCodeU P D J w e sig Kc n ((op.eval x sample).apply x) Q) →
      TrapCodeU P D J w e sig Kc (n+1) x Q

theorem TrapCodeU.bind (h : TrapCodeU P D J w e sig Kc n x Q)
    (next : ∀ y, Q y → TrapCodeU P D J w e sig Kc m y R) : TrapCodeU P D J w e sig Kc (n+m) x R := by
  induction h with
  | done q => rw [Nat.zero_add]; exact next _ q
  | step o pub skip rx mark kc ip g _ ih =>
    rw [Nat.succ_add]
    exact .step o pub skip rx mark kc ip g fun s log => ih s log next

theorem TrapCodeU.weaken (h : TrapCodeU P D J w e sig Kc n x Q) (f : ∀ y, Q y → R y) :
    TrapCodeU P D J w e sig Kc n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem TrapCodeU.mono (h : TrapCodeU P D J w e sig Kc n x Q)
    (f : ∀ {k a c o}, Kc k a c o → Kc' k a c o) : TrapCodeU P D J w e sig Kc' n x Q := by
  induction h with
  | done q => exact .done q
  | step o pub skip rx mark kc ip g _ ih => exact .step o pub skip rx mark (fun st => f (kc st)) ip g ih

theorem ATrackUS.trapCodeS (h : HighCert.ATrackUS P w C K D J n x Q) :
    TrapCodeU P D J w e sig (TameKcS C K D J w e sig) n x Q := by
  induction h with
  | done p => exact .done p
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    refine .step o ((Direct.HighCert.Public.direct site.stable).atView o.stable) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,fun _ => trap_readsDirect step site⟩,
        fun _ => .inr (.inl ⟨z,pc,op,step,site⟩)⟩)
      ip g fun sample _ => ih sample
  | @memory n z _ pc op site pub slot off ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    refine .step o (pub.atView site.stable) t.1.1.1 t.1.2 t.2
      (fun step => ⟨⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log] at mem
          exact st _ p v mem,step.mxKeeps t.1.1.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => (slot c _).page⟩,
        fun c => .inl fun _ hb act => step.protectedStep site (slot c) (off c) hb act⟩)
      ip g fun sample _ => ih sample

end Kernel.Proofs.Direct.SlotModel.SysTransition
