import Kernel.Proofs.ChildCreatePark
import Kernel.Proofs.ChildRowConsume
import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.FamilyVectorsPollFreshRxCheck
import Kernel.Proofs.ProcessPipeCallPark

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open SlotModel.FsRecovery.Close (file_fields)
open SlotModel.Schedule (stateWord roundSlot)
open RunGuardCold (ParkOutside ParkHandler ParkReturn)
open ChildRow (word Tick Consume)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret nr : Addr} {idle flag : Bool}
  {first n k j t l m : Nat} {q i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem noRaise (only : Exclusive a q) (bal : FsRun.Balanced a.cpu.external)
    (other : i ≠ 1) {fd : Addr}
    (writer : ∃ (d : Fin 32) (o : Fin 128), fd = bump d.val ∧
      slotNumber a.cpu.external i d = o.val+1 ∧ ofKind a.cpu.external o.val = 4 ∧
      (ofObj a.cpu.external o.val).toNat = q.val) : False := by
  obtain ⟨d,o,_,slot,tag,obj⟩ := writer
  obtain ⟨kind,row⟩ := ProcessPipeCall.fields a.cpu.external o
  rw [tag] at kind
  rw [FsRun.slot_read] at slot
  have bind : Binding a i d.val q true :=
    ⟨d,o,rfl,⟨slot,bal.holds i d o slot⟩,kind.symm,row.symm.trans obj⟩
  exact other (only.only i d.val true bind).1

private theorem emptyStep {src : Prop}
    (hit : Tick (traceWith e sig b) q t src (∃ v, Consume v e sig b t q))
    (before : word (traceWith e sig b) q t 16 = 0)
    (no : ¬ word (traceWith e sig b) q t 16 < word (traceWith e sig b) q (t+1) 16) :
    word (traceWith e sig b) q (t+1) 16 = 0 ∧
      word (traceWith e sig b) q (t+1) 12 = word (traceWith e sig b) q t 12 := by
  refine ⟨by omega,?_⟩
  rcases hit with quiet | ⟨_,⟨_,_,put⟩ | ⟨_,_,_,raise⟩ | ⟨v,read⟩⟩
  · exact quiet.hd
  · exact put.hd
  · exact raise.hd
  cases read with
  | head step _ =>
    have moved := (ChildRow.HeadStep.advance (s := traceWith e sig b) step).2.2.2.2.2
    exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le moved.pos moved.le) before).elim
  | lower _ _ step =>
    exact (ChildRow.CountStep.lower (s := traceWith e sig b) step).2.2.2.2.hd

theorem emptyBetween (le : j ≤ l)
    (initial : word (traceWith e sig b) q j 16 = 0)
    (head : word (traceWith e sig b) q j 12 = 0)
    (steps : ∀ t, j ≤ t → t < l →
      Tick (traceWith e sig b) q t True (∃ v, Consume v e sig b t q))
    (no : ∀ t, j ≤ t → t < l →
      ¬ word (traceWith e sig b) q t 16 < word (traceWith e sig b) q (t+1) 16) :
    word (traceWith e sig b) q l 16 = 0 ∧ word (traceWith e sig b) q l 12 = 0 := by
  induction l with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    exact ⟨initial,head⟩
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact ⟨initial,head⟩
    have before : j ≤ l := by omega
    obtain ⟨count,hd⟩ := ih before (fun t lo hi => steps t lo (by omega))
      (fun t lo hi => no t lo (by omega))
    obtain ⟨zero,eq⟩ := emptyStep (steps l before (Nat.lt_succ_self _))
      count (no l before (Nat.lt_succ_self _))
    exact ⟨zero,eq.trans hd⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readerLive (after : FsRun.RuntimeTables w y.cpu.external)
    (reader : Binding y 1 2 q false) : field y.cpu.external q 0 = 1 := by
  obtain ⟨d,_,o,num,kind,obj⟩ := reader.cell
  have active := FsRun.active_refs after.balanced (i := 1) (fd := d) (j := o)
    (by rw [FsRun.slot_read]; exact num)
  obtain ⟨tag,row⟩ := file_fields y.cpu.external o (idx := o.val+1) rfl
  exact (field_used _ q).trans (after.ends.holds active (.inl (tag.trans kind)) (row.trans obj))

theorem Exclusive.returned (old : Exclusive a q) (channels : ParkChannels)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (count : field y.cpu.external q 16 = 0) (head : field y.cpu.external q 12 = 0) :
    Exclusive y q := by
  have same := channels out
  have reader := (binding_iff (x := a) (y := y) same 1 2 q false).mpr old.reader
  exact ⟨readerLive out.facts.resources.tables reader,head,count,reader,
    (binding_iff same 1 3 q true).mpr old.writer,
    fun p fd wr held => old.only p fd wr ((binding_iff same p fd q wr).mp held)⟩

theorem Exclusive.parkIO (old : Exclusive x q) (run : stateWord x.cpu.external 1 = 1)
    (channels : ParkChannels)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (steps : Span e sig (ChildRow.LocalRowEdge w e sig j a) j a l y)
    (writes : ∀ t, j ≤ t → t < l →
      word (traceWith e sig b) q t 16 < word (traceWith e sig b) q (t+1) 16 →
      ∃ (d : Fin 32) (o : Fin 128), (view a).regs[6] = bump d.val ∧
        slotNumber a.cpu.external (roundSlot first n) d = o.val+1 ∧
        ofKind a.cpu.external o.val = 4 ∧ (ofObj a.cpu.external o.val).toNat = q.val) :
    Exclusive y q := by
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have opened := old.tables (y := a) (parkTables fr)
  have ne : roundSlot first n ≠ 1 := by
    intro eq
    have blocked := h.entry.blocked
    rw [eq,run] at blocked
    exact absurd blocked (by decide)
  have no (t : Nat) (lo : j ≤ t) (hi : t < l) :
      ¬ word (traceWith e sig b) q t 16 < word (traceWith e sig b) q (t+1) 16 :=
    fun rise => noRaise opened h.facts.resources.tables.balanced ne (writes t lo hi rise)
  have count : word (traceWith e sig b) q j 16 = 0 := by
    unfold word
    rw [h.facts.actual]
    exact opened.count
  have head : word (traceWith e sig b) q j 12 = 0 := by
    unfold word
    rw [h.facts.actual]
    exact opened.head
  obtain ⟨_,last,path⟩ := steps.traced h.facts.actual h.facts.covered
  have le : j ≤ l := Nat.le_trans (Nat.le_add_right _ _) out.elapsed
  have result := emptyBetween le count head (by
    intro t lo hi
    rcases path t lo hi b h.facts.actual h.facts.covered rfl rfl q with quiet | ⟨_,act⟩
    · exact .inl quiet
    exact .inr ⟨trivial,act.imp_right fun r => r.imp_right fun read => ⟨w,read⟩⟩) no
  unfold word at result
  rw [last] at result
  exact opened.returned channels out result.1 result.2

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)

theorem childCreateWaitTables {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
    {idle flag : Bool} {first n k j : Nat}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (RunGuardCold.ParkTick w e sig b) m j a
      (fun l c => RunGuardCold.ParkReturn w e sig b u ret idle flag 24 j a m l c ∧
        Frame Direct.FsRun.TableBytes a.cpu.external c.cpu.external) := by
  have stack : Direct.FamilyWait4.Stack (retrySp idle) := .inr (retrySp.choice idle)
  by_cases zero : roundSlot first n = 0
  · have hw := h.facts.boot.1
    have active : Transport.active a 0 := by
      unfold Transport.active
      rw [h.kept.root]
      exact h.entry.activeZero zero
    have root (v : Fin 16) (act : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 :=
      Option.some.inj (act.symm.trans active)
    have dma : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v →
        ¬ Direct.HighCert.Dma p := fun p v hit => HighCert.slot_away p v hit
    have nic : ∀ p v, UserCopy.Bulk.slotStores true (roundSlot first n) p v →
        ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := fun _ _ hit => slotNic hw hit
    obtain ⟨m,pos,raw⟩ := waitRetryRaw h nr
    have tk := waitTicksPairedP b (raw.map fun _ _ _ _ _ tick => CodeCheck.dropWait tick)
      h.facts.available root hw dma nic
    have full := Schedule.carry_prior tk.history h.facts.prior
    refine ⟨m,pos,(full.map fun _ _ _ _ _ hit => hit.2.1.tick).weaken ?_⟩
    rintro l c ⟨⟨path,lo,⟨_,_,⟨⟨_,res⟩,cs⟩⟩,_⟩,prior⟩
    refine ⟨waitParkReturn h (path.map fun _ _ _ _ _ hit => hit.2.1.tick) lo res prior
      (ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.2.1)) (waitOriginAt h res cs),?_⟩
    obtain ⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩ := res
    exact (waitActual hw stack done sh stable).mono fun _ hp => kept_tables stack hp
  obtain ⟨m,pos,plan⟩ := waitParkCaseTypedSKeep h nr (.inl zero)
  exact ⟨m,pos,(plan.map fun _ _ _ _ _ tick => tick.2.1).weaken
    fun out => ⟨out.1,out.2.mono fun _ hp => kept_tables stack hp⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot retrySp)
open Kernel.Proofs.Direct.SlotModel.SysTransition (procWord)
open RunGuardCold (ParkReturn ParkTick)
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k j : Nat}

private theorem finishTables {m : Nat}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (plan : Resume.PlanCost e sig (ParkTick w e sig b) m j a
      (Stage w e a (PollExit (roundSlot first n) (retrySp idle) 0x20858a
        (Direct.HighCert.mask w (view a))))) :
    Resume.PlanCost e sig (ParkTick w e sig b) m j a (fun l y =>
      ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame Direct.FsRun.TableBytes a.cpu.external y.cpu.external) := by
  have hw := h.facts.boot.1
  have stack := retrySp_stack idle
  refine (Schedule.carry_prior plan.history h.facts.prior).weaken ?_
  rintro l c ⟨⟨sp,le,⟨d,thr,mx1,res,_,kc,mx2⟩⟩,pr⟩
  have full := Through.result thr res
  have frame : Frame (RetryPollKept (retrySp idle) (roundSlot first n)) a.cpu.external c.cpu.external := by
    obtain ⟨_,_,_,_,_,_,y,⟨z,done,sh⟩,_,stable⟩ := full
    exact pollActual hw done sh stable
  refine ⟨pollParkReturn h sp le thr res pr (fun v => mx2 (mx1 v)) ?_,
    frame.mono fun _ hp => retryPollKept_tables stack hp⟩
  rcases h.facts.origin with ⟨r,ks⟩ | ⟨hu,r,ctx⟩
  · exact .inl ⟨r,SysTransition.KernelState.ofTrapResult ks full kc⟩
  obtain ⟨ready,_,kept,dk,caches,backing,_⟩ := full
  have ss : c.cpu.SS = a.cpu.SS := by
    rcases ctx.ss with k0 | ⟨old,n0⟩
    · exact (caches.ss k0).trans k0.symm
    · exact (caches.null old n0).trans n0.symm
  exact .inr ⟨hu,r,ctx.transfer ready.toReady (fun p hp => backing p (h.facts.back p hp))
    kept dk (caches.cs ctx.cs) ss (frame.mono fun _ => retryPollKept_boot stack)⟩

theorem childCreatePollTables
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) (view x).ram 14 = 30) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a
      (fun l y => ParkReturn w e sig b u ret idle flag 30 j a m l y ∧
        Frame Direct.FsRun.TableBytes a.cpu.external y.cpu.external) := by
  by_cases big : 32 < (count (Direct.HighCert.mask w (view a))).toNat
  · exact ⟨4,by decide,finishTables h
      ((pollInvalidPlanS h nr big).map fun _ _ _ _ _ tick => tick.1.1)⟩
  have small := Nat.le_of_not_lt big
  have hw := h.facts.boot.1
  have he := h.facts.boot.2.1
  have stack := retrySp_stack idle
  have mf := Direct.HighCert.mask_frame w (view a)
  have data : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    (h.facts.resources.words.1).frame (mf.mono fun q hq => by
      unfold UserMap.layoutArea Window at hq
      exact low_unmasked hw (by omega))
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mf.mono fun q hq => low_unmasked hw (slot_pages_low _ hq))
  have nzm : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram ≠ 0 := by
    have nz := (ProcessBoundary.family.work.physical.cut h.facts.boot h.facts.covered
      h.facts.seen).2.1.1.1.calibrated.nonzero
    rw [h.facts.actual] at nz
    have eq : Direct.NanoTime.mhz (Direct.HighCert.mask w (view a)).ram =
        Direct.NanoTime.mhz a.cpu.external :=
      mf.load (a := 0x20d200) (n := 64) ⟨by decide,by decide,fun q _ hq => low_unmasked hw (by
        simp only [BitVec.reduceToNat] at hq; omega)⟩
    exact fun zero => nz (eq.symm.trans zero)
  let target := Stage w e a
    (PollExit (roundSlot first n) (retrySp idle) 0x20858a (Direct.HighCert.mask w (view a)))
  by_cases zero : roundSlot first n = 0
  · obtain ⟨m,pos,front⟩ := pollFrontZeroXZ h nr zero small
    have start := front.map (Q := ParkTick w e sig b) fun _ _ _ _ _ tick => tick.1.1
    obtain ⟨d,plan⟩ := RunGuardCold.Cost.bindVariable (S := target) start fun st => by
      unfold target
      rw [zero] at tree st ⊢
      obtain ⟨d,rest⟩ := chainZeroX (sig := sig) (ret := 0x20858a) b he hw stack
        (by decide) small nzm data tree
        h.facts.common.files h.facts.common.balanced h.facts.common.ends
        (h.facts.common.memory.slots 0) (SysTransition.serviceRoot h zero) st
      exact ⟨d,rest.map fun _ _ _ _ _ tick => tick.1.1⟩
    exact ⟨m+d,by omega,finishTables h plan⟩
  have readyA : HighCert.Ready w e a :=
    HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma
  obtain ⟨m,pos,front⟩ := ParkHandler.pollFrontPlanS b he hw h nr zero small
    (pollJ.dma _) (pollJ.nic hw _)
  have start : Resume.PlanCost e sig (ParkTick w e sig b) m j a
      (Stage w e a (FrontEnd (roundSlot first n) (retrySp idle) 0x20858a
        (Direct.HighCert.mask w (view a)))) := by
    refine (front.map fun _ _ _ _ _ tick => tick.1.1).weaken ?_
    rintro l c ⟨⟨sp,_,⟨⟨_,res⟩,kc⟩⟩,hm⟩
    exact ⟨a,⟨readyA,h.facts.segments,.refl _,.refl _,.refl _,fun _ hp => hp,h.facts.available⟩,
      id,res,hm,kc,Trap.MxKeeps.along sp (fun hit => (SysTransition.CodeCheck.check hit).1.1.1.2)⟩
  obtain ⟨d,plan⟩ := RunGuardCold.Cost.bindVariable (S := target) start fun st => by
    obtain ⟨d,rest⟩ := chainNonzeroS (sig := sig) (ret := 0x20858a) b he hw stack (by decide) zero small nzm
      data tree h.facts.common.files h.facts.common.balanced h.facts.common.ends
      (h.facts.common.memory.slots _) st
    exact ⟨d,rest.map fun _ _ _ _ _ tick => tick.1.1⟩
  exact ⟨m+d,by omega,finishTables h plan⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
open RunGuardCold (ParkOutside ParkHandler ParkReturn ParkTick)

theorem Exclusive.waitOrPoll {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {q : Fin 16}
    {idle flag : Bool} {first n k j l : Nat}
    (old : Exclusive x q)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 24 ∨
      procWord (roundSlot first n) x.cpu.external 14 = 30)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Exclusive y q := by
  have plans : ∃ m, 0 < m ∧ Resume.PlanCost e sig (ParkTick w e sig b) m j a
      (fun r y => ParkReturn w e sig b u ret idle flag
        (procWord (roundSlot first n) x.cpu.external 14) j a m r y ∧
        Frame FsRun.TableBytes a.cpu.external y.cpu.external) := by
    rcases nr with wait | poll
    · rw [wait]
      exact SlotModel.SysTransition.childCreateWaitTables h wait
    rw [poll]
    exact SlotModel.Borrow.Poll.childCreatePollTables h poll
  obtain ⟨m,pos,plan⟩ := plans
  obtain ⟨r,y,lo,hi,_,_,out,frame⟩ := ProcessSwitch.byUser plan (fun tick => tick.1.1.kernel)
    h.facts.actual h.facts.covered le user
  have pre : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  exact ⟨m,r,y,by omega,hi,out,old.tables ((parkTables pre).trans frame)⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel
open SlotModel.Schedule (stateWord roundSlot)
open SlotModel.SysTransition (procWord)
open RunGuardCold (ParkOutside ParkHandler ParkReturn)
open ChildRow (Body)
open Kernel.Proofs.Direct.PrepCopy
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {sp ret nr : Addr}
  {q i : Fin 16} {idle flag : Bool} {first n k j l m : Nat} {z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem bodyStable {p : Addr} (hw : valid w) (hp : Body q p) :
    Resume.StableByte w p := by
  refine Direct.FsRun.Records.stable ?_ hw
  unfold Direct.FsRun.Records
  unfold Body Window at hp
  omega

theorem Exclusive.atReturn (old : Exclusive a q) (channels : ParkChannels)
    (out : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (fr : Frame (Body q) a.cpu.external y.cpu.external) : Exclusive y q := by
  have cn := Pipe.count_nat q
  have hd := Pipe.head_nat q
  have count : Pipe.count y.cpu.external q = Pipe.count a.cpu.external q := by
    refine fr.load (a := Pipe.countAddr q) (n := 32) ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold Body Window
    omega
  have head : Pipe.head y.cpu.external q = Pipe.head a.cpu.external q := by
    refine fr.load (a := Pipe.headAddr q) (n := 32) ⟨by omega,by omega,?_⟩
    intro p lo hi
    unfold Body Window
    omega
  apply old.returned channels out
  · exact (ChildRow.countEq (fun _ => y) q 0).trans
      ((congrArg BitVec.toNat count).trans ((ChildRow.countEq (fun _ => a) q 0).symm.trans old.count))
  exact (ChildRow.headEq (fun _ => y) q 0).trans
    ((congrArg BitVec.toNat head).trans ((ChildRow.headEq (fun _ => a) q 0).symm.trans old.head))

omit [Kernel.Proofs.NetworkConfig] in
theorem readBody (st : SysRead.Stack sp)
    (empty : field a.cpu.external q 16 = 0)
    (res : SysRead.Post i sp ret (view a) z) :
    Frame (Body q) a.cpu.external z.ram := by
  have outside (p : Addr) (hp : Body q p) : SysRead.outside sp i p := by
    unfold Body Window at hp
    constructor
    · have lo := st.lo
      unfold SysRead.stable Window
      omega
    intro hit
    have := UserCopy.Bulk.slot_high hit
    omega
  cases res.effect with
  | stopped h => exact h.frame.mono fun p hp => (outside p hp).1
  | @regular o _ _ _ h =>
    refine h.frame.mono fun p hp => ⟨outside p hp,?_⟩
    have bounds := Direct.FsRecovery.reference_nat o.isLt
    have offset : (Transport.openFileAddr .pinned o.val+16).toNat =
        (Transport.openFileAddr .pinned o.val).toNat+16 := addr_sum _ 16 (by omega)
    unfold Body Window at hp
    unfold Window
    omega
  | @pipe _ r _ _ _ pos h =>
    have ne : r.val ≠ q.val := by
      intro eq
      have same : r = q := Fin.ext eq
      subst r
      have cnt : SysRead.available (view a).ram q = 0 :=
        (ChildRow.countEq (fun _ => a) q 0).symm.trans empty
      unfold SysRead.amount at pos
      rw [cnt] at pos
      omega
    refine h.frame.mono fun p hp => ⟨outside p hp,?_⟩
    unfold Body Window at hp
    unfold Window
    rw [Pipe.head_nat]
    omega

section
open SlotModel.DwordCompare.Write Kernel.Proofs.KernelObjects.Ramfs

omit [Kernel.Proofs.NetworkConfig] in
theorem unselectedBody (src : SlotModel.DwordCompare.Write.Source w i sp ret (view a))
    (absent : ¬ ∃ (d : Fin 32) (o : Fin 128), (view a).regs[6] = bump d.val ∧
      KernelObjects.FdPipe.slotNumber a.cpu.external i d = o.val+1 ∧
      ofKind a.cpu.external o.val = 4 ∧ (ofObj a.cpu.external o.val).toNat = q.val)
    (res : RawPost w (view a) i sp ret z) :
    Frame (Body q) a.cpu.external z.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have l16 := src.area.lower
  have l64 := src.area.deepBase src.deep
  have a80 : (sp+80).toNat = sp.toNat + 80 := addr_sum sp 80 (by omega)
  have kb : kbuf.toNat = 0x629980 := rfl
  have cb := countBound (view a).regs[1]
  rcases res with low | ⟨k,val,wr⟩
  · cases low with
    | stop _ _ out =>
      refine out.frame.mono fun r hr => ?_
      unfold Body Window at hr
      simp only [Window]
      omega
    | fail _ out =>
      refine out.frame.mono fun r hr => ?_
      unfold Body Window at hr
      simp only [spill,Window]
      omega
    | pipe p path _ _ _ _ out =>
      have other : p.val ≠ q.val := by
        intro eq
        have same : p = q := Fin.ext eq
        subst p
        exact absent path.live
      have dn := Pipe.data_nat p
      have cn := Pipe.count_nat p
      refine out.frame.mono fun r hr => ?_
      unfold Body Window at hr
      simp only [buffered,spill,Pipe.outsideWrite,Window]
      omega
  have ob := ofileAddr_bounds k.isLt
  have ib := inodeAddr_toNat wr.reg.bound
  have rb := wr.reg.bound
  refine wr.frame.mono fun r hr => ?_
  unfold Body Window at hr
  simp only [fileOutside,fileFrame,buffered,spill,outsideOffset,ColdGuardWrite.outside,
    ColdGuardWrite.offPool,HighCopy.PoolLog,fileIndex,Window]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem writeBody (src : SlotModel.DwordCompare.Write.Source w i sp ret (view a))
    (bal : Direct.FsRun.Balanced a.cpu.external) (old : Exclusive a q) (ne : i ≠ 1)
    (res : RawPost w (view a) i sp ret z) :
    Frame (Body q) a.cpu.external z.ram :=
  unselectedBody src (noRaise old bal ne) res
end

theorem Exclusive.scalar (old : Exclusive x q) (run : stateWord x.cpu.external 1 = 1)
    (channels : ParkChannels)
    (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (num : procWord (roundSlot first n) x.cpu.external 14 = 0 ∨
      procWord (roundSlot first n) x.cpu.external 14 = 1)
    (le : j ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, j < r ∧ r ≤ l ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        j a m r y ∧ Exclusive y q := by
  have hw := h.facts.boot.1
  have fr : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have opened := old.tables (y := a) (parkTables fr)
  rcases num with read | write
  · rw [read]
    obtain ⟨cost,pos,plan⟩ := SlotModel.SysTransition.readParkFrames h read
    obtain ⟨r,c,lo,hi,_,_,out,_,_,_,res⟩ := ProcessSwitch.byUser plan
      (fun tick => tick.2.1.1.1.kernel) h.facts.actual h.facts.covered le user
    obtain ⟨_,_,_,_,_,_,z,result,_,stable⟩ := res
    have stack := (SlotModel.SysTransition.ParkHandler.readEntry h read).2.2.1
    have body := readBody (a := a) stack opened.count result
    exact ⟨cost,r,c,by omega,hi,out,opened.atReturn channels out
      (body.trans (stable.mono fun _ hp => bodyStable hw hp))⟩
  rw [write]
  obtain ⟨cost,pos,plan⟩ := SlotModel.SysTransition.writeParkFrames h write
  obtain ⟨r,c,lo,hi,_,_,out,_,_,_,res⟩ := ProcessSwitch.byUser plan
    (fun tick => tick.2.1.1.1.kernel) h.facts.actual h.facts.covered le user
  obtain ⟨_,_,_,_,_,_,z,result,_,stable⟩ := res
  have other : roundSlot first n ≠ 1 := by
    intro eq
    have blocked := h.entry.blocked
    rw [eq,run] at blocked
    exact absurd blocked (by decide)
  have src := (SlotModel.SysTransition.ParkHandler.writeEntry h write).2
  have body := writeBody src h.facts.resources.tables.balanced opened other result
  exact ⟨cost,r,c,by omega,hi,out,opened.atReturn channels out
    (body.trans (stable.mono fun _ hp => bodyStable hw hp))⟩

end Kernel.Proofs.Direct.ChildCreate
