import Kernel.Proofs.ProcessFilesListDirectory
import Kernel.Proofs.UserCopyReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs Kernel.Proofs.Direct
open SlotModel (KernelHandler KernelState)
open SlotModel.FsRun.FamilyFiles
open RunGuardCold.Fresh (SegEnd HistKept)
open NetRun.DenialVisit (Widen)

def Slots (a c : PlatformState) : Prop :=
  ∀ i, Frame (c6iMetalLayout.slotRange i).contains a.cpu.external c.cpu.external

def StablePlan (e : PlatformEnv) (sig : SignalSchedule) (P : Check)
    (n i : Nat) (a : PlatformState) (R : Resume.Post) : Prop :=
  Resume.PlanCost e sig P n i a fun j c => R j c ∧ Slots a c

section
variable {e : PlatformEnv} {sig : SignalSchedule} {P : Check}

theorem here {i : Nat} {b : PlatformState} {R : Resume.Post} (r : R i b) :
    StablePlan e sig P 0 i b R := Resume.PlanCost.here ⟨r,fun _ => Frame.refl _⟩

theorem weaken {i n : Nat} {b : PlatformState} {R S : Resume.Post}
    (path : StablePlan e sig P n i b R) (f : ∀ {j c}, R j c → S j c) :
    StablePlan e sig P n i b S :=
  Resume.PlanCost.weaken path fun h => ⟨f h.1,h.2⟩

theorem bindVariable {R S : Resume.Post} {i n : Nat} {x : PlatformState}
    (p : StablePlan e sig P n i x R)
    (next : ∀ {j y}, R j y → ∃ m, StablePlan e sig P m j y S) :
    ∃ m, StablePlan e sig P (n+m) i x S := by
  apply RunGuardCold.Cost.bindVariable p
  rintro _ _ ⟨q,pre⟩
  obtain ⟨cost,tail⟩ := next q
  exact ⟨cost,Resume.PlanCost.weaken tail fun h => ⟨h.1,fun i => (pre i).trans (h.2 i)⟩⟩
end

abbrev Cost (e : PlatformEnv) (sig : SignalSchedule) (P : Check) :=
  StablePlan e sig (fun k a c o => P k a c o ∧ ProcessFiles.Ordinary.test e sig k a)

section
variable [Kernel.Proofs.NetworkConfig]
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h : PlatformState} {k j l cost : Nat} {n : BitVec 16} {Q : View → Prop}
  {slot : Fin 16}

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  Cost e sig (DentsVisit w e sig b)

theorem followFrom {x : View} (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : SlotModel.SysTransition.Driver.Framed.FilePC.Proof cost x Q) (mt : Matches x (view a)) :
    Plan w e sig b cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ ∃ y, Q y ∧ Matches y (view c) := by
  have path := ProcessFiles.Ordinary.follow (i := k)
    (Widen.input SlotModel.SysTransition.History.protectedInput)
    handler rd kc (ProcessFiles.Ordinary.fileLeaf proof) mt
  refine (CopyGuard.Caller.PlanCost.map (Q := DentsVisit w e sig b)
    (CopyGuard.Caller.PlanCost.history path)
    (fun _ _ _ _ _ hit => dentsOrdinary rd.world hit)).weaken ?_
  rintro t c ⟨span,_,post,seg,keep,data,_,result⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => leafHistory hit
  refine ⟨⟨SegEnd.ofHistory hist rd post seg keep data,result⟩,?_⟩
  intro i
  exact hist.fold (fun _ z => Frame (c6iMetalLayout.slotRange i).contains
    a.cpu.external z.cpu.external) (.refl _) fun _ _ _ _ prev _ hit =>
    prev.trans ((SlotModel.ClockRow.checkedOutside hit.1.kernel).mono
      (SlotModel.NanoTime.slot_outside rd.world i))

theorem follow (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : KernelState a)
    (proof : SlotModel.SysTransition.Driver.Framed.FilePC.Proof cost (view a) Q) :
    Plan w e sig b cost k a fun t c =>
      SegEnd w e sig b k a t c ∧ ∃ y, Q y ∧ Matches y (view c) :=
  followFrom handler rd kc proof (.refl _)

theorem continueWith {P Q : Resume.Post} (steps : Plan w e sig b cost k a P)
    (next : ∀ {t c}, P t c → ∃ len, Plan w e sig b len t c Q) :
    ∃ len, Plan w e sig b len k a Q := by
  obtain ⟨len,plan⟩ := bindVariable steps next
  exact ⟨cost+len,plan⟩

end

open ProcessFiles.Listing (Staged Padded pad)

variable {j i : Nat}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h a : PlatformState} {slot : Fin 16} {l k : Nat} {n : BitVec 16}
    {bytes : List UInt8}

variable [Kernel.Proofs.NetworkConfig]

theorem clearRecord (handler : KernelHandler w e sig) (fd : DentsInput w e slot h)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k a)
    (base : DentsBase (view h).regs (view h).ram n (view a).ram)
    (count : DentsCount j (view a)) (pc : (view a).pc = 0x2044ea) (room : j < 56)
    (idx : (view a).regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (data : Staged (view a).ram bytes) (length : bytes.length = 72*j) :
    Plan w e sig b (9 + Direct.Fill.cost 72) k a fun t c =>
      SegEnd w e sig b k a t c ∧ DentsCleared j i (view a).ram (view c) ∧
      (view c).regs[14] = (view a).regs[14] ∧ Padded (view c).ram j bytes := by
  apply Resume.PlanCost.bind (m := Direct.Fill.cost 72) (follow (k := k) (b := b) handler seg.ready seg.kernel
    (count.listCall pc room idx))
  rintro u d ⟨⟨front,x,⟨fill,dir,arg,buf⟩,mt⟩,first⟩
  have call := fill.transfer mt
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before (base.after call.frame).frame
  have run := listOutput (b := b) (k := u) handler ctx.ready front.kernel
    (filesRestricted before ctx.ready.world hm) fd.entry.slot (call.trackBefore room w slot)
  refine Resume.PlanCost.weaken run ?_
  rintro t c ⟨body,y,post,rel⟩
  refine ⟨⟨front.trans body,call.cleared room post rel.direct,?_,?_⟩,?_⟩
  · rw [rel.regs,post.regs 14 (by decide) (by decide),mt.regs,dir]
  · have staged := (data.before (by omega) buf).frame (by omega) mt.mem
    refine pad staged length room ?_ post rel.direct
    unfold Direct.Fill.value
    rw [mt.regs,arg]
    rfl

  intro slot' p hp
  have high := UserState.slot_high hp
  have low := dentsAddrNat room
  have fixed : Fill.outside 0x123feb0 (dentsAddr j) 72 p := by
    unfold Fill.outside Fill.away Window
    simp only [BitVec.reduceToNat]
    omega
  exact (rel.mem p (.inr ⟨by omega,by omega⟩)).trans ((post.frame p fixed).trans (first slot' p hp))

end Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory

set_option maxHeartbeats 14000000

copy_replay Harness.Proofs.ToolsDirReplay [
  Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.Cost,
  Kernel.Proofs.Direct.ProcessFiles.Listing.followFrom =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.followFrom,
  Kernel.Proofs.Direct.ProcessFiles.Listing.follow =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.follow,
  Kernel.Proofs.Direct.ProcessFiles.Listing.continueWith =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.continueWith,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.clearRecord =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.clearRecord,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory.here
] in
  Kernel.Proofs.Direct.ProcessFiles.Listing.enter
  Kernel.Proofs.Direct.ProcessFiles.Listing.batch
  Kernel.Proofs.Direct.ProcessFiles.Listing.search
  Kernel.Proofs.Direct.ProcessFiles.Listing.emit

set_option maxHeartbeats 1200000

namespace Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs Kernel.Proofs.Direct Kernel.Proofs.Direct.ProcessFiles
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open SlotModel.FsRun.FamilyFiles
open SlotModel.SysSeek (ReadByte rowRead)
open SlotModel (KernelHandler KernelState)
open ProcessView.Files (Description Inode File offset)
open ProcessFiles.Listing (Packed reads names)
open Harness.Proofs.ToolsDirReplay.Kernel.Proofs.Direct.ProcessFiles.Listing (enter batch search emit)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x h : PlatformState} {i : Fin 16} {l : Nat} {o : Description} {u : Inode}

theorem directoryPlan [Kernel.Proofs.NetworkConfig] (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x2043b0) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (a : ScalarInput x h) (records : Frame ReadByte x.cpu.external h.cpu.external)
    (ptr : ofilePointer (fstatNumber h i) = ofileAddr o.val)
    (held : File x i x.cpu.GPR[7].toNat o u) (domain : Domain x.cpu.external) :
    ∃ cost, 0 < cost ∧ Plan w e sig b cost l h
      (Packed w e sig b (fstatNumber h i) l h x.cpu.external u
        (offset x.cpu.external o) (min x.cpu.GPR[2].toNat 4096 / 72)) := by
  have beginPlan := enter (b := b) (l := l) fd handler pc kc
  suffices ∃ cost, Plan w e sig b (51 + cost) l h
      (Packed w e sig b (fstatNumber h i) l h x.cpu.external u
        (offset x.cpu.external o) (min x.cpu.GPR[2].toNat 4096 / 72)) by
    obtain ⟨cost,path⟩ := this
    exact ⟨51+cost,by omega,path⟩
  apply bindVariable beginPlan
  rintro k c ⟨seg,start⟩
  have fr := records.trans (reads start.loop.base.frame)
  have cap := start.capacity
  rw [a.len] at cap
  have dir : (view c).regs[14].toNat = u.val := by
    rw [start.directory,ptr,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
    have obj : ofObj (view c).ram o.val = ofObj x.cpu.external o.val := rowRead fr o 8 32 (by decide)
    exact (congrArg BitVec.toNat obj).trans (object_at held)
  have cursor : (view c).regs[12].toNat = offset x.cpu.external o := by
    rw [start.cursor,ptr]
    exact positionAt fr o
  refine batch search emit (names domain) fd handler hm
    (records.mono fun _ hp => .inl (.inl hp)) seg start.loop cap dir
    (bytes := []) rfl ?_ ?_
  · intro t ht; exact False.elim (Nat.not_lt_zero _ ht)
  · rw [cursor,Nat.sub_zero]
    intro tail last rest
    exact rest

end Harness.Proofs.ProcessWorkspace.StartView.ToolsDirectory
