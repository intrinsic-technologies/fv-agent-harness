import Kernel.Proofs.ProcessOutMkdirFrames
import Kernel.Proofs.ProcessFilesMkdir
import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.SlotModelJournalFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.SymbolRegions Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun.Resolve SlotModel.HighCert ProcessFiles
open Direct.FsRun (Records)
open Direct.FsRun.Paths (OtherRecords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x : View} {Q R : View → Prop} {i m n k : Nat} {a b c : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem recordStep {u v : Ram} (fr : Frame Records u v) : Update u v :=
  .of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
    (Direct.FsRun.metadata_agreement (fr.mono fun _ hp => Direct.FsRun.TableBytes.records (.inl hp)))
    (by simp [ramfsInvSupport]))

def Writes (i : Nat) (u v : Ram) : Prop :=
  Update u v ∧ Frame (OtherRecords i) u v

omit [Kernel.Proofs.NetworkConfig] in
theorem Writes.trans {u v z : Ram} (a : Writes i u v) (b : Writes i v z) : Writes i u z :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem untouched {u v : Ram} (fr : Frame Records u v) : Writes i u v :=
  ⟨recordStep fr,fr.mono fun _ h => h.1⟩

def Steps (w : InitialWorld) (i : Nat) : Nat → View → (View → Prop) → Prop
  | 0, x, Q => Q x
  | n+1, x, Q => CopyTrackS w 1 x fun y => Writes i x.ram y.ram ∧ Steps w i n y Q

omit [Kernel.Proofs.NetworkConfig] in
theorem Steps.first (h : Steps w i (n+1) x Q) :
    CopyTrackS w 1 x (fun y => Writes i x.ram y.ram ∧ Steps w i n y Q) := h

omit [Kernel.Proofs.NetworkConfig] in
theorem Steps.bind (h : Steps w i n x Q) (next : ∀ y, Q y → Steps w i m y R) :
    Steps w i (n+m) x R := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add]; exact next _ h
  | succ n ih =>
    rw [Nat.succ_add,Steps]
    exact h.first.weaken fun _ step => ⟨step.1,ih step.2⟩

def Keep (p : Addr) : Prop := StackCopy.PhysKeep p ∨ Records p

abbrev Quiet (w : InitialWorld) :=
  SlotModel.HighCert.ATrackS w True Keep (fun _ => False) (fun _ _ => False)

omit [Kernel.Proofs.NetworkConfig] in
theorem quietSteps (h : Quiet w n x Q) : Steps w i n x Q := by
  induction h with
  | done post => exact post
  | @issue _ z _ _ op site eq g safe tame _ ih =>
    rw [Steps]
    exact .issue site eq g (fun s p v h keep => safe s p v h (.inl keep)) tame
      fun s => .done ⟨untouched (SysTransition.journalFrame (z := (op.eval z s).write) _
        (fun p v h keep => safe s p v h (.inr keep))),ih s⟩
  | @memory _ z _ _ op site pub slot off eq g log safe tame _ ih =>
    rw [Steps]
    exact .memory site pub slot off eq g log (fun s p v h keep => safe s p v h (.inl keep)) tame
      fun s => .done ⟨untouched (SysTransition.journalFrame (z := (op.eval z s).write) _
        (fun p v h keep => safe s p v h (.inr keep))),ih s⟩

abbrev Tame (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :=
  TameCheckS True StackCopy.PhysKeep (fun _ => False) (fun _ _ => False) w e sig

theorem copyStep (edge : Edge e sig k a c o)
    (hit : SysTransition.WithRx (NanoTime.Sys.WithControl
      (KernelCode.Checked (fun _ => False) (fun _ _ => False) w e sig (Tame w e sig))) k a c o) :
    CopyTickS w e sig k a c o :=
  ⟨⟨⟨⟨hit.1.1.1,hit.1.1.2.1⟩,hit.1.2⟩,hit.2⟩,
    fun hb actual => SlotEdgeK.protected hb actual edge hit.1.1.2.2 trivial⟩

def Cursor (w : InitialWorld) (i : Nat) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => SlotModel.HighCert.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧
    DataKept b c ∧ ∃ x, Steps w i n x Q ∧ Direct.HighCert.Matches (fun _ => False) x (view c) ∧
      Frame (Resume.StableByte w) x.ram c.cpu.external

theorem Steps.plan (h : Steps w i n (view b) Q) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e b) (state : KernelState b) :
    Resume.PlanCost e sig (ClearFrameTick w e sig i) n k b
      (fun _ => KernelResult (fun _ => False) w e b Q) := by
  have start : Cursor w i e b Q n k b := ⟨ready,state,.refl _,.refl _,_,h,.refl _,.refl _⟩
  have safe : Direct.HighCert.Protects w (fun _ _ => False) := fun _ _ impossible => impossible.elim
  refine .segment (Inv := Cursor w i e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ?_ ?_ id (fun step => step)
    (fun done => done) ?_
  · rintro m j a ⟨rd,sa,prior,data,y,code,hy,fy⟩ more blocked
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rx := code.first.toC.headRx
    have cur : KernelCode.Cursor (fun _ => False) (fun _ _ => False) w e sig (Tame w e sig)
        b (fun _ _ => True) (fun z => Writes i y.ram z.ram ∧ Steps w i q z Q) 1 j a :=
      ⟨rd,sa,prior,data,trivial,y,code.first.code safe,hy,fy⟩
    have txt := NanoTime.Sys.cursorText cur (by decide)
    obtain ⟨m',c,o,mv,edge,chk,⟨post,sc,prior',data',_,z,last,hz,fz⟩,carry⟩ :=
      KernelCode.normal Direct.HighCert.Policy.none cur (by decide) blocked
    obtain rfl : m' = 0 := by omega
    cases last with
    | done fin =>
      have left : Writes i a.cpu.external y.ram :=
        untouched fun p hp => (fy p (hp.stable rd.world)).symm
      have right : Writes i z.ram c.cpu.external :=
        untouched (fz.mono fun _ hp => hp.stable rd.world)
      have writes := (left.trans fin.1).trans right
      exact ⟨q,c,o,rfl,edge,⟨⟨copyStep edge ⟨⟨chk,⟨fun _ => txt,rd.masked⟩⟩,rxEdge_of_site hy rx⟩,
        writes.1⟩,writes.2⟩,⟨post,sc,prior',data',z,fin.2,hz,fz⟩,carry⟩
  · rintro m j a ⟨rd,sa,prior,data,y,code,hy,fy⟩ more go
    obtain ⟨q,rfl⟩ : ∃ q, m = q+1 := ⟨m-1,by omega⟩
    have rx := code.first.toC.headRx
    have cur : KernelCode.Cursor (fun _ => False) (fun _ _ => False) w e sig (Tame w e sig)
        b (fun _ _ => True) (fun z => Writes i y.ram z.ram ∧ Steps w i q z Q) 1 j a :=
      ⟨rd,sa,prior,data,trivial,y,code.first.code safe,hy,fy⟩
    have txt := NanoTime.Sys.cursorText cur (by decide)
    have skipA : Kernel.Proofs.Registry.PC.skip a := fun eq =>
      code.first.toP.headSkip (hy.pc.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := handler rd.toReady sa.segments txt go
    obtain ⟨post,kept,_,res⟩ := KernelCode.resume (J := fun _ _ => False) p rd
      Direct.HighCert.Policy.none trivial
    have skipD : Kernel.Proofs.Registry.PC.skip d := by
      unfold Kernel.Proofs.Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have rxD : d.cpu.RIP ≠ Direct.FsRun.lm.rxCopyEntryPc := by
      rw [p.trip.delivery.rip]
      decide
    have en : KernelPauseStep w e sig j a d o := ⟨.enter rd sa.segments (phase p),.enter p⟩
    have lv : KernelPauseStep w e sig (j+1) d c r := ⟨.leave rd sa.segments (phase p),.leave p⟩
    have enter : Writes i a.cpu.external d.cpu.external :=
      untouched (en.slot.stable.mono fun _ hp => hp.stable rd.world)
    have leave : Writes i d.cpu.external c.cpu.external :=
      untouched (lv.slot.stable.mono fun _ hp => hp.stable rd.world)
    exact ⟨_,c,p.trip.detour
      ⟨⟨copyStep p.trip.enter ⟨⟨⟨.pause en,TameCheck.pause en (physPause en) skipA,
        fun _ => .inr (.inr en)⟩,⟨fun _ => txt,rd.masked⟩⟩,rxEdge_of_site hy rx⟩,
        enter.1⟩,enter.2⟩
      ⟨⟨copyStep p.trip.leave ⟨⟨⟨.pause lv,TameCheck.pause lv (physPause lv) skipD,
        fun _ => .inr (.inr lv)⟩,NanoTime.Sys.pauseLeaveControl p⟩,.inl rxD⟩,
        leave.1⟩,leave.2⟩,
      ⟨post,p.kernel sa,prior.trans kept,data.trans p.data,y,code,hy.trans res,
        fy.trans p.trip.restore.frame⟩,p.consumes⟩
  · rintro _ _ _ rfl ⟨post,sc,kept,data,y,fin,rel,frame⟩
    exact ⟨post,sc,kept,data,y,fin,rel,frame⟩

end Kernel.Proofs.Direct.ProcessOutside.Mkdir
