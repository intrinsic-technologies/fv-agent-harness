import Kernel.Proofs.ProcessOutOpenBytesSpec
import Kernel.Proofs.ProcessOutOpenFollow
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.ProcessFilesMkdir

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.ProcessView
open SlotModel
open SlotModel.FsRecovery.Close (ReleaseAll)
open SlotModel.FsRun.SysOpen (segOfLeaves)
open Registry.PC.Avoid (OtherCert)
open NetRun.DenialVisit (Leaf Widen)
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l t i n : Nat} {b a c d : PlatformState} {x : View} {Q : View → Prop}
  {P : Addr → Prop} {u : Files.Inode} {p : Addr}

def Data (i : Nat) (p : Addr) : Prop :=
  Window (inodeAddr i).toNat 16 p ∨ Window ((inodeAddr i).toNat + 104) 8192 p

theorem Data.inside (h : Data i p) : Window (inodeAddr i).toNat 8296 p := by
  unfold Data Window at h
  unfold Window
  omega

theorem Data.table (hi : i < 256) (h : Data i p) : Window 0x222ae0 0x206800 p := by
  have bounds := inodeAddr_bounds hi
  have win := h.inside
  unfold Window at win ⊢
  omega

theorem Data.input (hi : i < 256) (h : Data i p) : Inputs p := by
  have win := h.table hi
  unfold Window at win
  exact SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)

theorem dataOther {j : Nat} (hi : i < 256) (hj : j < 256) (ne : i ≠ j) (h : Data i p) :
    Direct.FsRun.Paths.OtherRecords j p := by
    have bounds := inodeAddr_bounds hi
    have win := h.inside
    have sep := inodeAddr_apart hi hj ne
    unfold Window at win
    unfold Direct.FsRun.Paths.OtherRecords Direct.FsRun.Records Window
    exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem region (u : Files.Inode) (p : Addr) :
    Region u p ↔ Data u.val p ∨ c6iMetalLayout.ramfsPool.contains p := by
  unfold Region Data
  rw [inodeAddr_toNat u.isLt,or_assoc]

theorem sizeLoad {m r : Ram} (hi : i < 256) (fr : Frame (Data i) m r) :
    inoSize r i = inoSize m i := by
  have bounds := inodeAddr_bounds hi
  have pos : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  refine fr.load (a := inodeAddr i + 8) (n := 64) ⟨by omega,by omega,?_⟩
  intro q low high
  exact .inl ⟨by omega,by omega⟩

theorem trans (first : Live e sig k a l c) (last : Live e sig l c t d) : Live e sig k a t d := by
  intro u pos
  have tail := last u pos
  have fr := tail.fold (fun _ y => Frame (Region u) c.cpu.external y.cpu.external)
    (Frame.refl _) fun _ _ _ _ prev _ hit => prev.trans hit
  have eq := sizeLoad u.isLt (fr.mono fun q h => (region u q).mpr (.inl h))
  have mid : 0 < Files.size c.cpu.external u := by
    rw [ProcessFiles.size_read] at pos ⊢
    rwa [← eq]
  exact (first u mid).trans tail

def Step : Check := fun _ a _ _ => a.cpu.CPL = 0

def Tracked (e : PlatformEnv) (sig : SignalSchedule) (P : Check) (n i : Nat) (b : PlatformState)
    (R : Resume.Post) : Prop :=
  Resume.PlanCost e sig P n i b (fun j c => R j c ∧ Live e sig i b j c)

namespace Tracked
variable {B : Check}

theorem here {i : Nat} {b : PlatformState} {R : Resume.Post} (h : R i b) :
    Tracked e sig B 0 i b R :=
  Resume.PlanCost.here ⟨h,fun _ _ => .zero _ _⟩

theorem weaken {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : Tracked e sig B n i b R) (f : ∀ {j c}, R j c → S j c) :
    Tracked e sig B n i b S :=
  Resume.PlanCost.weaken path fun ⟨h,frames⟩ => ⟨f h,frames⟩

theorem bindVariable {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (path : Tracked e sig B n i x R)
    (next : ∀ {j y}, R j y → ∃ m, Tracked e sig B m j y S) :
    ∃ m, Tracked e sig B (n+m) i x S := by
  refine RunGuardCold.Cost.bindVariable path ?_
  rintro j y ⟨out,before⟩
  obtain ⟨m,tail⟩ := next out
  exact ⟨m,Resume.PlanCost.weaken tail fun ⟨post,after⟩ => ⟨post,trans before after⟩⟩

end Tracked

theorem merge {m r : Ram} (data : Frame (Data u.val) m r)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m r) : Frame (Region u) m r :=
  fun p h => ((region u p).mp h).elim (data p) (pool p)

theorem useSize (mt : Matches x (view c)) (hu : 0 < Files.size c.cpu.external u) :
    inoSize x.ram u.val ≠ 0 := by
  have eq : inoSize c.cpu.external u.val = inoSize x.ram u.val :=
    sizeLoad u.isLt (mt.mem.mono fun _ => Data.input u.isLt)
  rw [ProcessFiles.size_read,eq] at hu
  intro zero
  rw [zero] at hu
  exact absurd hu (by decide)

variable [Kernel.Proofs.NetworkConfig]

theorem follow (handler : KernelHandler w e sig) (rd : SlotModel.Ready w e a)
    (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (cert : OtherCert P n x Q) (inp : ∀ q, P q → Inputs q)
    (sub : ∀ q, Widen ReleaseAll q → P q)
    (protect : ∀ {y}, Q y → ∀ j, j < 256 → inoSize y.ram j ≠ 0 → ∀ q, Data j q → P q) :
    Tracked e sig Step n k a (fun l c =>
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
  · intro u pos
    apply route.map
    intro _ _ _ _ _ hit
    exact merge (hit.1.1.frame.mono (protect ok u.val u.isLt (useSize rel pos)))
      ((SlotModel.ClockRow.checkedOutside hit.1.1.kernel).mono fun _ => ProcessFiles.poolOutside rd.world)

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
