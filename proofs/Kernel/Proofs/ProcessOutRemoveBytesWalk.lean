import Kernel.Proofs.ProcessOutRemoveBytesEdit
import Kernel.Proofs.ProcessOutRenameBytesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
open Kernel.Proofs.Direct.ProcessOutside
open Kernel.Proofs.Direct.ProcessOutside.Remove (Payload Region Scope Covers readScope)
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.KernelObjects.Ramfs (inoSize)
open Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n l : Nat} {x y : View} {Q : View → Prop} {P : Addr → Prop}

def Privileged : Check := fun _ u _ _ => u.cpu.CPL = 0

abbrev ByteSpan (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (l : Nat) (c : PlatformState) (u : Files.Inode) :=
  Span e sig (fun _ b d _ => Frame (Region u) b.cpu.external d.cpu.external) k a l c

def Surviving (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState)
    (l : Nat) (c : PlatformState) : Prop :=
  ∀ u, 0 < Files.size c.cpu.external u → ByteSpan e sig k a l c u

omit [Kernel.Proofs.NetworkConfig] in
theorem readSize (same : Matches x y) (u : Files.Inode) (pos : 0 < Files.size y.ram u) :
    0 < Files.size x.ram u := by
  have eq : inoSize y.ram u.val = inoSize x.ram u.val :=
    same.mem.load (n := 64) (((FsRecovery.Inode.inode u.isLt).sub 8 8 (by decide)).mono
      fun _ => Workspace.input)
  rw [ProcessFiles.size_read,eq] at pos
  rw [ProcessFiles.size_read]
  exact pos

omit [Kernel.Proofs.NetworkConfig] in
theorem regionOf {m r : Ram} {u : Files.Inode}
    (low : Frame (Payload u) m r) (pool : Frame c6iMetalLayout.ramfsPool.contains m r) :
    Frame (Region u) m r := by
  rintro p (hdr | blocks | data)
  · exact low p (.inl hdr)
  · exact low p (.inr blocks)
  · exact pool p data

theorem walkBytes (scope : Scope P) (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Registry.PC.Avoid.OtherCert P n x Q) :
    Resume.PlanCost e sig Privileged n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧
      (∀ u, (∀ p, Payload u p → P p) → ByteSpan e sig k a j b u) ∧
      ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Registry.PC.Avoid.followOther (i := k) scope.input handler rd ks cert mt
  refine (path.history.map (Q := Privileged) fun _ _ _ _ _ hit => hit.1.1.kernel.priv.1).weaken ?_
  rintro j b ⟨span,_,post,kernel,keep,data,mx,out⟩
  have walk := span.map (Q := Resolve.WalkTick w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.mono scope.journal,hit.1.2⟩
  have steps := walk.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := walk.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => HighCert.replayPresent edge hit.replays p (prev p hp)
  refine ⟨steps,⟨ticks,post,kernel,keep,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post keep old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,Resolve.walkRestricted walk hm,?_,out⟩
  intro u sub
  exact span.map fun _ _ _ _ _ hit =>
    regionOf (hit.1.1.frame.mono sub) (PutKeptIntact.poolStep rd.world hit)

theorem readBytes (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : PutJournal.Cert n x Q) :
    Resume.PlanCost e sig Privileged n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ (∀ u, ByteSpan e sig k a j b u) ∧
      ∃ y, Q y ∧ Matches y (view b)) := by
  refine (walkBytes (k := k) readScope base handler rd ks hm mt cert).weaken ?_
  rintro j b ⟨steps,seg,mem,frames,out⟩
  exact ⟨steps,seg,mem,fun u => frames u (fun _ hp => .inr hp.table),out⟩

variable {q : Kind} {i : Fin 16} {rs : Regs} {m : Ram}

theorem Call.resolveBytes (h : Call q i rs m x) (resolve : ResolvePrefix) (mt : Matches x (view a))
    (handler : KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Privileged cost k a (fun j b =>
      Resolve.Linked.CallResult w e sig k a 0x123fe40 (q.pc 42) j b ∧
      ∀ u, ByteSpan e sig k a j b u) := by
  have fetch : memLoad (view a).ram 0x123fef8 64 = q.pc 42 := by
    refine (mt.mem.load (n := 64) ?_).trans h.ret
    slot_guard []
  have out : Resolve.Outputs (view a) 0x123fe40 := by
    constructor <;> simp only [mt.regs,h.dir,h.ino] <;> decide
  have lookup : ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ResolveTick w e sig) cost k a
      (Resolve.Linked.CallResult w e sig k a 0x123fe40 (q.pc 42)) := by
    refine resolve (k := k) (s := 0x123fe40) (ret := q.pc 42) handler inputs.ready ks hm (mt.pc.trans h.pc)
      (by rw [mt.regs]; exact h.sp) ⟨by decide,by decide⟩ fetch
      (by rw [mt.regs]; exact h.proc) ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_
      ?_ out (by cases q <;> decide) inputs.cwd inputs.parents
    · rw [mt.regs,h.path]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,h.name]
      exact ⟨by decide,by decide⟩
    · rw [mt.regs,h.name,h.path]
      decide
  obtain ⟨n,pos,plan⟩ := lookup
  refine ⟨n,pos,(plan.history.map (Q := Privileged) fun _ _ _ _ _ hit => hit.priv).weaken ?_⟩
  rintro j b ⟨path,_,out⟩
  refine ⟨out,?_⟩
  intro u
  apply path.map
  intro _ _ _ _ _ hit
  refine regionOf (hit.2.mono ?_) (hit.pool inputs.ready.world)
  intro p hp
  have table := hp.table
  exact .inr ⟨table.1,by unfold Window at table; omega⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
