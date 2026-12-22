import Kernel.Proofs.ProcessFileBytesFollow
import Kernel.Proofs.ProcessFilesTrap
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite.Observed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition
open _root_.Kernel.Proofs.Direct.ProcessFiles.Ordinary (test Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {α : Type} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {P : α → Ram → Prop} {C : Prop} {A Q : View → Prop} {n i : Nat}
    {b start : PlatformState} {x : View}

abbrev Sites (w : InitialWorld) (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) :=
  TameKcS C PhysKeep (fun _ => False) (HighCopy.PoolLog w) w e sig

def Tick (w : InitialWorld) (C : Prop) (P : α → Ram → Prop) (e : PlatformEnv)
    (sig : SignalSchedule) : Check := fun k a c o =>
  CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
    (WithRx (Sites w C e sig)) k a c o ∧ ∀ r, P r a.cpu.external

def Cursor (w : InitialWorld) (C : Prop) (P : α → Ram → Prop) (A : View → Prop)
    (e : PlatformEnv) (sig : SignalSchedule) (start : PlatformState) (Q : View → Prop) :
    Resume.Assertion Nat := fun n i b =>
  SysTransition.Files.CodeCursorUK True A (fun _ => False) (HighCopy.PoolLog w) w e sig (Sites w C e sig)
    start (fun _ _ => True) Q n i b ∧
  ∀ r, ByteTrack.Cursor w C PhysKeep (P r) e start (fun _ _ => True)
    (fun y => P r y.ram) n i b

theorem Cursor.here (cur : Cursor w C P A e sig start Q n i b)
    (more : n ≠ 0)
    (stable : ∀ r, ∀ {m t}, P r m → Frame (Resume.StableByte w) m t → P r t) :
    ∀ r, P r b.cpu.external := by
  intro r
  obtain ⟨_,_,_,_,_,_,_,_,track,_,fr⟩ := cur.2 r
  cases n with
  | zero => exact (more rfl).elim
  | succ n =>
    rw [ByteTrack] at track
    exact stable r track.1 fr

theorem normal (hw : valid w)
    (stable : ∀ r, ∀ {m t}, P r m → Frame (Resume.StableByte w) m t → P r t) :
    Resume.Normal e sig (fun k a c o => Tick w C P e sig k a c o ∧ test e sig k a)
      (Resume.Eligible sig) (Cursor w C P A e sig start Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  intro n i b cur more blocked
  have safe := HighCopy.PoolLog.protects hw
  obtain ⟨m,c,o,mv,edge,chk,after,carry⟩ :=
    SysTransition.Files.codeNormalUK safe Direct.HighCert.Policy.none cur.1 more blocked
  refine ⟨m,c,o,mv,edge,⟨⟨chk.1,Cursor.here cur more stable⟩,chk.2⟩,⟨after,?_⟩,carry⟩
  intro r
  obtain ⟨j,d,s,mv',edge',_,rest,_⟩ :=
    ByteTrack.normal (stable r) safe Direct.HighCert.Policy.none (cur.2 r) more blocked
  have same : m = j := Nat.succ.inj (mv.symm.trans mv')
  subst j
  obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans edge')
  exact rest

theorem pauses (handler : Trap.Handler w e sig)
    (stable : ∀ r, ∀ {m t}, P r m → Frame (Resume.StableByte w) m t → P r t) :
    Resume.Pauses e sig (fun k a c o => Tick w C P e sig k a c o ∧ test e sig k a)
      (Resume.Eligible sig) (Cursor w C P A e sig start Q) (fun n => n = 0) := by
  intro n i b cur more go
  have mark := Cursor.here cur more stable
  obtain ⟨⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩,_⟩ := cur.1
  have checked : test e sig i b := by
    cases proof with
    | done => exact (more rfl).elim
    | step _ _ _ _ site _ _ _ _ => exact fun eq => site (hx.pc.symm.trans eq)
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b ∧
      (b.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc ∨ StackCopy.RxOutAt (regRdx b.cpu)) := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ skip rx _ _ hpc _ _ =>
      have eq : b.cpu.RIP = pc := hx.pc.trans hpc
      refine ⟨?_,fun hit => skip (eq.symm.trans hit),?_⟩
      · rw [eq]
        exact site.bytes.1
      · rcases rx with ne | out
        · exact .inl fun hit => ne (eq.symm.trans hit)
        · refine .inr ?_
          have regs : b.cpu.GPR = _ := hx.regs
          change StackCopy.RxOutAt b.cpu.GPR[2]
          rw [regs]
          exact out
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,s,p⟩ := handler h.toReady seg ip.1 go
  have en : Trap.Interruption w e sig i b d o := .enter p
  have lv : Trap.Interruption w e sig (i+1) d c s := .leave p
  have mid : ∀ r, P r d.cpu.external :=
    fun r => stable r (mark r) (Trap.Interruption.stable en)
  have pol : HighCert.Policy e sig
      (HighCert.TrapSecure (fun _ => False) (HighCopy.PoolLog w) w e sig)
      (fun _ => False) (fun _ _ => True) := Direct.HighCert.Policy.none
  obtain ⟨post,keep,inv',res⟩ := HighCert.Guarded.trapResume p h pol inv
  have rxMid : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [p.trip.delivery.rip]; decide
  have skipMid : Registry.PC.skip d := by unfold Registry.PC.skip; rw [p.trip.delivery.rip]; decide
  have checkedMid : test e sig (i+1) d := by unfold test; rw [p.trip.delivery.rip]; decide
  have enCheck : Sites w C e sig i b d o :=
    TameKcS.pause en fun _ hp => PhysKeep.nmi hp
  have lvCheck : Sites w C e sig (i+1) d c s :=
    TameKcS.pause lv fun _ hp => PhysKeep.nmi hp
  refine ⟨_,c,p.trip.detour
      ⟨⟨⟨⟨⟨.pause en,before⟩,enCheck,ip.2.2⟩,ip.2.1⟩,mark⟩,checked⟩
      ⟨⟨⟨⟨⟨.pause lv,FaultDispatch.Journal.mid p⟩,lvCheck,.inl rxMid⟩,skipMid⟩,mid⟩,checkedMid⟩,
    ⟨⟨⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
      fun q hq => keep _ (back q hq),inv',x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,
      fun _ => .inl p.cs⟩,?_⟩,p.consumes⟩
  intro r
  obtain ⟨_,_,_,_,_,_,_,y,track,hy,fy⟩ := cur.2 r
  exact ⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
    fun q hq => keep _ (back q hq),inv',y,track,hy.trans res,fy.trans p.trip.restore.frame⟩

theorem follow (hw : valid w)
    (code : HighCert.FileTrack A w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) n x Q)
    (tracks : ∀ r, ByteTrack w C PhysKeep (P r) n x (fun y => P r y.ram))
    (stable : ∀ r, ∀ {m t}, P r m → Frame (Resume.StableByte w) m t → P r t)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : Direct.HighCert.Matches (fun _ => False) x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (kc : Direct.SysTransition.kernelCode b.cpu.CS) :
    Cost e sig (Tick w C P e sig) n i b (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e b Q c ∧
        Direct.SysTransition.kernelCode c.cpu.CS ∧ ∀ r, P r c.cpu.external) := by
  have init : Cursor w C P A e sig b Q n i b :=
    ⟨⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,trivial,x,SysTransition.Files.fileTrapCode code,same,fr⟩,
       fun _ => kc⟩,
     fun r => ⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,trivial,x,tracks r,same,fr⟩⟩
  refine Resume.PlanCost.segment (Inv := Cursor w C P A e sig b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) init (normal hw stable)
    (pauses handler stable) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨⟨post,sc,kept,data,cache,back,_,y,fin,rel,frame⟩,cs⟩,allBytes⟩
  cases fin with
  | done result =>
    refine ⟨⟨post,sc,kept,data,cache,back,y,result,rel,frame⟩,cs trivial,?_⟩
    intro r
    obtain ⟨_,_,_,_,_,_,_,_,last,_,keptByte⟩ := allBytes r
    exact stable r last keptByte

end Kernel.Proofs.Direct.SlotModel.RamfsWrite.Observed
