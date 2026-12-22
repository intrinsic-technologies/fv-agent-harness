import Kernel.Proofs.ProcessFilePoolOpenReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode generation)
open SlotModel
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.SysOpen (segOfLeaves Area)
open SlotModel.FsRun.Pipe2.Pool (Used)
open Registry.PC.Avoid (OtherCert)
open NetRun.DenialVisit (Leaf Widen LeafCert)
open RunGuardCold.Fresh (SegEnd)
open ProcessFilePool (Headers)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n : Nat} {x : View} {Q : View → Prop} {S : Resume.Post}
  {P A : Addr → Prop}

def Joint (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (n i : Nat) (b : PlatformState)
    (R : Resume.Post) : Prop :=
  Resume.PlanCost e sig P n i b (fun j c => R j c ∧ Both e sig i b j c)

namespace Joint
variable {B : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem here {i : Nat} {b : PlatformState} {R : Resume.Post} (h : R i b) :
    Joint e sig B 0 i b R :=
  Resume.PlanCost.here ⟨h,Held.here,fun _ _ _ => .zero _ _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : Joint e sig B n i b R) (f : ∀ {j c}, R j c → S j c) :
    Joint e sig B n i b S :=
  Resume.PlanCost.weaken path fun ⟨h,frames⟩ => ⟨f h,frames⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bindVariable {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Tracked e sig B n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Joint e sig B m j y S) :
    ∃ m, Joint e sig B (n+m) i x S := by
  refine RunGuardCold.Cost.bindVariable path ?_
  rintro j y ⟨out,before⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,Resume.PlanCost.weaken tail fun ⟨post,after⟩ => ⟨post,Prior.thenBoth before after⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ofReturned {R : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Returned e sig B n i x R) : Joint e sig B n i x R :=
  Resume.PlanCost.weaken path fun ⟨h,held,live⟩ => ⟨h,held,fun u _ => live u⟩

end Joint

theorem attachJoint {l : Nat} {c : PlatformState} {R : Resume.Post} (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Joint e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Joint e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨cost,plan⟩ := h
  exact ⟨cost,plan.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

theorem jointStep (handler : SlotModel.KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (hm : restricted w a.cpu.external) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (next : ∀ l c y, SegEnd w e sig b k a l c → restricted w c.cpu.external → Q y →
      Matches y (view c) → ∃ m, Joint e sig Step m l c S) :
    ∃ m, Joint e sig Step m k a S := by
  have path := Pool.follow (k := k) (b := b) handler rd kc mt cert input subset
    used (fun _ _ => field)
  obtain ⟨m,total⟩ := Joint.bindVariable path (S := S) (by
    rintro l c ⟨seg,hc,y,q,rel⟩
    exact next l c y seg (hc hm) q rel)
  exact ⟨n+m,total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
