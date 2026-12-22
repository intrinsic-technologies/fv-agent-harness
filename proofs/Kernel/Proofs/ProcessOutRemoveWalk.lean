import Kernel.Proofs.ProcessOutRemoveEdit
import Kernel.Proofs.ProcessOutRemoveFrame

namespace Kernel.Proofs.Direct.ProcessOutside.PutJournal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m n : Ram} {i : Nat}

theorem kept.input (p : Addr) (hp : kept p) : Inputs p := by
  rcases hp with old | inside
  · exact Widen.input (fun _ => Journal.kept_input) p old
  unfold Window at inside
  exact .inl (.inl (by omega))

theorem kept.update (fr : Frame kept m n) : Update m n :=
  PutKept.update (i := 4) (by decide) (by decide) (fr.mono fun _ hp => hp.imp_right And.left)

theorem edited.input (p : Addr) (hp : edited i p) : Inputs p :=
  kept.input p (hp.imp_right And.left)

theorem edited.update (lo : 4 ≤ i) (hi : i < 256) (bound : 3 ≤ (inoParent m i).toNat)
    (fr : Frame (edited i) m n) : Update m n ∧ 3 ≤ (inoParent n i).toNat := by
  have b := inodeAddr_bounds hi
  have off : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have eq : inoParent n i = inoParent m i := by
    refine fr.load (a := inodeAddr i + 24) (n := 32) ⟨by omega,by omega,?_⟩
    intro p l r
    exact .inr ⟨by unfold Window; omega,.inr (by unfold Window; omega)⟩
  have next : 3 ≤ (inoParent n i).toNat := by rw [eq]; exact bound
  have same (j : Nat) (hj : j < 256) (ne : i ≠ j) : Fields m n j := by
    have bj := inodeAddr_bounds hj
    have apart := inodeAddr_apart hi hj ne
    refine Fields.of_slot hj (fr.mono ?_)
    intro p hp
    unfold Window at hp
    exact .inr ⟨by unfold Window; omega,.inl (by unfold Window; omega)⟩
  refine ⟨⟨fun j hj => same j (by omega) (by omega),?_⟩,next⟩
  intro old
  have work := same 3 (by decide) (by omega)
  refine ⟨(work 24 32 (by decide)).symm.trans old.workParent,
    (work 40 40 (by decide)).symm.trans old.workName,?_⟩
  intro j low hj used link
  by_cases ne : i = j
  · subst j
    exact next
  have h := same j hj ne
  have parent : inoParent m j = inoParent n j := h 24 32 (by decide)
  rw [← parent]
  exact old.linked j low hj (fun z => used (h.id.symm.trans z)) (h.links.trans link)

end Kernel.Proofs.Direct.ProcessOutside.PutJournal

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.ProcessFiles (Update)
open Kernel.Proofs.KernelObjects.Ramfs (inoParent)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n l : Nat} {x : View} {Q : View → Prop}

def OutsideStep : Check := fun _ u v _ => Update u.cpu.external v.cpu.external

theorem outsideSpan (path : Span e sig OutsideStep k a l c) :
    Update a.cpu.external c.cpu.external :=
  path.fold (fun _ d => Update a.cpu.external d.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ old _ hit => old.trans hit

variable [Kernel.Proofs.NetworkConfig]

theorem walkOutside {P : Addr → Prop} (H : Ram → Prop) (inp : ∀ p, P p → Inputs p)
    (sub : ∀ p, Registry.PC.Journal.kept p → P p) (init : H a.cpu.external)
    (step : ∀ {m r}, H m → Frame P m r → Update m r ∧ H r)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Registry.PC.Avoid.OtherCert P n x Q) :
    Resume.PlanCost e sig OutsideStep n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Registry.PC.Avoid.followOther (i := k) inp handler rd ks cert mt
  have carried := SysTransition.costCarry (H := fun _ z => H z.cpu.external)
    (X := OutsideStep) path.history init (by
      intro t u v o _ hit prev
      exact step prev hit.1.1.frame)
  refine (carried.map (Q := OutsideStep) fun _ _ _ _ _ hit => hit.2).weaken ?_
  rintro j b ⟨⟨span,_,post,kernel,keep,data,mx,out⟩,_⟩
  have walk := span.map (Q := Resolve.WalkTick w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.mono sub,hit.1.2⟩
  have steps := walk.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := walk.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => HighCert.replayPresent edge hit.replays p (prev p hp)
  exact ⟨steps,⟨ticks,post,kernel,keep,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post keep old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,Resolve.walkRestricted walk hm,out⟩

theorem walkRead (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : PutJournal.Cert n x Q) :
    Resume.PlanCost e sig OutsideStep n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ ∃ y, Q y ∧ Matches y (view b)) :=
  walkOutside (fun _ => True) PutJournal.kept.input (fun _ hp => .inl (.inl hp)) trivial
    (fun _ fr => ⟨PutJournal.kept.update fr,trivial⟩) base handler rd ks hm mt cert

theorem walkEdit {i : Nat} (q : Kind) (lo : 4 ≤ i) (hi : i < 256) (parent : 3 ≤ (inoParent x.ram i).toNat)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : OutsideCert q i n x Q) :
    Resume.PlanCost e sig OutsideStep n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  cases q
  · exact RenameRun.Steps.follow base handler rd ks hm mt cert
  have same : inoParent a.cpu.external i = inoParent x.ram i :=
    mt.mem.load (n := 32) (((FsRecovery.Inode.inode hi).sub 24 4 (by decide)).mono
      fun _ => Workspace.input)
  exact walkOutside (a := a) (P := PutJournal.edited i) (fun m => 3 ≤ (inoParent m i).toNat)
    PutJournal.edited.input (fun _ hp => .inl (.inl hp)) (by rw [same]; exact parent)
    (PutJournal.edited.update lo hi) base handler rd ks hm mt cert

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
