import Kernel.Proofs.ProcessFilePoolOpenInstall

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

def Returned (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (n i : Nat) (b : PlatformState)
    (R : Resume.Post) : Prop :=
  Resume.PlanCost e sig P n i b (fun j c => R j c ∧ Later e sig i b j c)

namespace Returned
variable {B : Check}

omit [Kernel.Proofs.NetworkConfig] in
theorem here {i : Nat} {b : PlatformState} {R : Resume.Post} (h : R i b) :
    Returned e sig B 0 i b R :=
  Resume.PlanCost.here ⟨h,Held.here,fun _ _ => .zero _ _⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : Returned e sig B n i b R) (f : ∀ {j c}, R j c → S j c) :
    Returned e sig B n i b S :=
  Resume.PlanCost.weaken path fun ⟨h,frames⟩ => ⟨f h,frames⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bindVariable {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Returned e sig B n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Returned e sig B m j y S) :
    ∃ m, Returned e sig B (n+m) i x S := by
  refine RunGuardCold.Cost.bindVariable path ?_
  rintro j y ⟨out,before⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,Resume.PlanCost.weaken tail fun ⟨post,after⟩ => ⟨post,Later.trans before after⟩⟩

end Returned

theorem attach {l : Nat} {c : PlatformState} {R : Resume.Post} (seg : SegEnd w e sig b k a l c)
    (h : ∃ cost, Returned e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b l c l' c' ∧ R l' c')) :
    ∃ cost, Returned e sig Step cost l c (fun l' c' =>
      SegEnd w e sig b k a l' c' ∧ R l' c') := by
  obtain ⟨cost,plan⟩ := h
  exact ⟨cost,plan.weaken fun ⟨s,r⟩ => ⟨seg.trans s,r⟩⟩

theorem followBack (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : OtherCert P n x Q) (inp : ∀ q, P q → Inputs q)
    (sub : ∀ q, Widen ReleaseAll q → P q)
    (keepFile : ∀ q, Used a.cpu.external q → P q)
    (protect : ∀ {y c}, Q y → Matches y (view c) → ∀ u, ProcessFilePool.Present c u → ∀ q, Field u q → P q) :
    Returned e sig Step n k a (fun l c =>
      SegEnd w e sig b k a l c ∧ (restricted w a.cpu.external → restricted w c.cpu.external) ∧
      ∃ y, Q y ∧ Matches y (view c)) := by
  have path := Registry.PC.Avoid.followOther (i := k) inp handler rd kc cert mt
  refine (path.history.map (Q := Step) (fun _ _ _ _ _ hit => hit.1.1.kernel.priv.1)).weaken ?_
  rintro l c ⟨route,_,post,seg,keep,data,_,y,ok,rel⟩
  have leaves : Span e sig (Leaf ReleaseAll w e sig) k a l c := by
    apply route.map
    rintro _ _ _ _ _ ⟨⟨log,skip⟩,other⟩
    exact ⟨⟨log.mono sub,skip⟩,other⟩
  refine ⟨⟨segOfLeaves rd.world leaves rd post seg keep data,?_,y,ok,rel⟩,?_⟩
  · intro hm
    exact leaves.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.1.1.kernel.run.frame.mono fun _ hp => .inr (.inr hp))
  · refine ⟨Held.used route fun hit => hit.1.1.frame.mono keepFile,?_⟩
    intro v pos
    apply route.map
    intro _ _ _ _ _ hit
    exact sameField (hit.1.1.frame.mono (protect ok rel v pos))

theorem followNext (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : OtherCert P n x Q) (inp : ∀ q, P q → Inputs q)
    (sub : ∀ q, Widen ReleaseAll q → P q)
    (keepFile : ∀ q, Used a.cpu.external q → P q)
    (protect : ∀ {y c}, Q y → Matches y (view c) → ∀ u, ProcessFilePool.Present c u → ∀ q, Field u q → P q)
    (cont : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Returned e sig Step m l c S) :
    ∃ m, Returned e sig Step m k a S := by
  have path := followBack (k := k) (b := b) handler rd kc mt cert inp sub keepFile protect
  obtain ⟨m,total⟩ := Returned.bindVariable path (S := S) (by
    rintro l c ⟨seg,_,y,q,rel⟩
    exact cont l c y seg q rel)
  exact ⟨n+m,total⟩

theorem journalStep (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert Journal n x Q)
    (cont : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Returned e sig Step m l c S) :
    ∃ m, Returned e sig Step m k a S :=
  Pool.followNext handler rd kc mt cert input subset used (fun _ _ _ _ => field) cont

theorem maskStep (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : LeafCert (Masked A) n x Q)
    (away : ∀ {q}, Used a.cpu.external q → ¬ A q)
    (cont : ∀ l c y, SegEnd w e sig b k a l c → Q y → Matches y (view c) →
      ∃ m, Returned e sig Step m l c S) :
    ∃ m, Returned e sig Step m k a S := by
  refine Pool.followNext (b := b) handler rd kc mt cert (fun q hp => input q (narrow q hp))
    (fun q hp => (OpenVisit.subset q hp).imp_left Or.inl)
    (fun _ h => .inl (.inr ⟨h.headers,away h⟩)) ?_ cont
  intro _ _ _ _ v _ q h
  unfold Field Window at h
  exact .inl (.inl (.inr ⟨v.val,q.toNat - (inodeAddr v.val).toNat,v.isLt,by omega,by omega,
    .inl (by omega)⟩))

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
