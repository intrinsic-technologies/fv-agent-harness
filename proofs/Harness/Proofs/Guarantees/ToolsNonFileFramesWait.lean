import Harness.Proofs.Guarantees.ClosureLaunch
import Harness.Proofs.ProcessWorkspaceInputs
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessWaitStatusReturn
import Kernel.Proofs.ProcessPipeCallFollow
import Kernel.Proofs.World
import Kernel.Spec.Guarantees.ProcessView.Steps
import Kernel.Proofs.FamilyWait4SlotCopy
import Kernel.Proofs.UserStateRegion
import Kernel.Proofs.FamilyWait4SlotBody
import Kernel.Proofs.FamilyWait4SlotKeep
import Kernel.Proofs.NanoTimeSlotFrame
import Kernel.Proofs.VisitWaitFreshBody
import Kernel.Proofs.ProcessSwitchWaitBarrier
import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.ScheduleRunParkDispatchCut

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option pp.structureInstances false

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie AtZombie AtFree AtCopy Saved saved_push
  freeRam pidAt Below)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {k : Nat} {i : Fin 16}

private theorem statusCopy (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (hk : k < 16) (ip : x.pc = 0x201c50) (sp : x.regs[4] = S)
    (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (some : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = .some k)
    (nz : x.regs[2] ≠ 0) (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w x).ram i)
    (backed : UserRun.SlotBacked (Direct.HighCert.mask w x).ram i)
    (present : Direct.Present (Direct.HighCert.mask w x).ram)
    (good : Direct.UserCopy.Access.result (Direct.HighCert.mask w x).ram true i x.regs[2] 4 = 0)
    (logJ : ∀ m, Frame (fun p => ¬ Below S p) (Direct.HighCert.mask w x).ram m →
      ∀ a v, HighCopy.RxLog m i x.regs[2] (S - 52) 4 a v → J a v) (ci : C → i ≠ 0) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcS C (fun _ => False) J w e sig) n x (fun y => ∃ z : View,
      (∃ m, Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x) ((pidAt m k).setWidth 64)
          (freeRam m k) z ∧
        Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
          (Direct.HighCert.mask w x).ram m ∧ UserRun.SlotBacked m i) ∧
      Direct.HighCert.Shadow w z y) := by
  obtain ⟨nc,run⟩ := SlotModel.FamilyWait4.copyOutWaitS (S := S) (k := k) (i := i) (C := C) (K := PhysKeep)
    (J := J) (m := (Direct.HighCert.mask w x).ram) (va := x.regs[2]) hw
  have head := (HighCert.ATrackS.ofStack (w := w) (C := C) (D := fun _ => False) (J := J) (K := PhysKeep)
    (atCopyX (x := Direct.HighCert.mask w x) stack hk ip sp caller some nz) phys_kstack)
  have seg := head.bind (k := nc + 1 + 8) (R := fun z' => ∃ m, AtFree S k m z' ∧
      Saved S (Direct.HighCert.mask w x) m ∧
      Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.HighCert.mask w x).ram m ∧ UserRun.SlotBacked m i) fun z ⟨w',a,atc⟩ => by
    obtain ⟨fr,sv,pres⟩ := copyFacts stack a atc
    have lay : Direct.UserMap.LayoutWords z.ram :=
      layout.frame (fr.mono fun _ hp => Direct.FamilyWait4.layout_away stack hp)
    have pages : Frame (SlotInit.pages i) (Direct.HighCert.mask w x).ram z.ram :=
      fr.mono fun _ hp => Direct.FamilyWait4.pages_away stack hp
    have tz : UserState.Tree z.ram i := tree.frame pages
    have bz : UserRun.SlotBacked z.ram i :=
      backed.frame (fr.mono fun _ hp => Direct.FamilyWait4.range_away stack hp)
    have goodz : Direct.UserCopy.Access.result z.ram true i x.regs[2] 4 = 0 := by
      rw [Direct.UserCopy.Access.result_frame pages]
      exact good
    refine ((run stack atc a.r15 (a.r12.trans proc) lay pages (fun _ => ⟨tz,bz,pres present⟩)
      (fun _ a v h => logJ _ fr a v h) ci phys_kstack (fun p hp => PhysKeep.lt32 hp) (stack_phys stack)).weaken
        fun _ r => r.success goodz (SlotModel.FamilyWait4.copySpace stack) bz).bind (k := 8)
      fun y post => ?_
    have keep (j : Nat) (hj : j < 32) (ne : j ∉ [0,1,2,4,6,7]) : z.regs[j] = w'.regs[j] :=
      atc.keep j hj ne
    have sv' : Saved S (Direct.HighCert.mask w x) y.ram :=
      Direct.FamilyWait4.saved_away (i := i) stack sv (post.frame.mono fun _ h => ⟨h.1,h.2⟩)
    have fy : Frame (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.HighCert.mask w x).ram y.ram :=
      (fr.mono fun _ h => h.1).trans (post.frame.mono fun _ h => ⟨fun s => h.1 (scratch_below stack s),h.2⟩)
    exact (HighCert.ATrackS.ofStack (w := w) (K := PhysKeep)
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterOk stack hk post.pc
        (post.sp.trans (copy_sp stack)) (post.bp.trans ((keep 5 (by decide) (by decide)).trans a.bp))
        (post.bx.trans ((keep 3 (by decide) (by decide)).trans a.bx))
        (post.r14.trans ((keep 14 (by decide) (by decide)).trans a.r14)) post.result) phys_kstack).weaken
      fun z' af => ⟨y.ram,af,sv',fy,post.backed⟩
  refine ⟨_,((ATrackS.trapCodeSR seg (Direct.HighCert.Shadow.masked w x) hw safe).mono .inl).bind
    (m := 2 + 15) fun y ⟨z,⟨m,af,sv,fm,bm⟩,sh⟩ => ?_⟩
  have z3z : memLoad z.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3#32 := by
    obtain ⟨_,_,_,z3⟩ := Direct.FamilyWait4.firstZombie_spec 16 0 k some
    have pfr := Direct.FamilyWait4.push_frame stack (Direct.HighCert.mask w x)
    have st : memLoad (Direct.HighCert.mask w x).ram (Direct.FamilyWait4.slot k) 32 = 3 :=
      (pfr.load (slot_notBelow stack hk)).symm.trans z3
    have sn := slot_notBelow stack hk
    have inside : Inside (fun p => ¬ Below S p ∧ ¬ (c6iMetalLayout.slotRange i).contains p)
        (Direct.FamilyWait4.slot k) (32/8) :=
      ⟨sn.1,sn.2.1,fun p lo hi => ⟨sn.2.2 p lo hi,fun hit => by
        have h1 := UserCopy.Bulk.slot_high hit
        rw [Direct.FamilyWait4.slot_toNat hk] at hi
        omega⟩⟩
    rw [af.ram,← slot_field hk]
    exact (fm.load inside).trans st
  refine ((freeShadowS (C := C) hk sh hw safe af.pc af.bx z3z).mono fun h => .inr ⟨_,h⟩).bind (m := 15)
    fun y2 ⟨z2,pc2,regs2,_,ram2,sh2⟩ => ?_
  have sp2 : z2.regs[4] = S - 88 := by rw [regs2]; exact af.sp
  have r14 : z2.regs[14] = 0 := by rw [regs2]; exact af.r14
  have di : z2.regs[7] = (pidAt m k).setWidth 64 := by rw [regs2]; exact af.di
  have ram : z2.ram = freeRam m k := by rw [ram2,af.ram]
  exact (stackCodeS hw safe (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FamilyWait4.afterFree
    stack hk pc2 sp2 r14 di ram sv low) sh2).weaken fun y3 ⟨z3,r,sh3⟩ => ⟨z3,⟨m,r,fm,bm⟩,sh3⟩

open Kernel.Proofs.Direct.FamilyWait4 (stateAt)

private theorem statusBody (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w x).ram)
    (tree : UserState.Tree (Direct.HighCert.mask w x).ram i)
    (backed : UserRun.SlotBacked (Direct.HighCert.mask w x).ram i)
    (present : Direct.Present (Direct.HighCert.mask w x).ram)
    (logJ : ∀ m, Frame (fun p => ¬ Below S p) (Direct.HighCert.mask w x).ram m →
      ∀ a v, HighCopy.RxLog m i x.regs[2] (S - 52) 4 a v → J a v) (ci : C → i ≠ 0) :
    ∃ n, TrapCodeX (fun _ => False) J w e sig (WaitKcS C (fun _ => False) J w e sig) n x (fun y => ∃ z : View,
      WaitDone S (Direct.HighCert.mask w x) i z ∧ Direct.HighCert.Shadow w z y) := by
  have pfr := Direct.FamilyWait4.push_frame stack (Direct.HighCert.mask w x)
  cases hz : firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 with
  | none =>
    obtain ⟨n,code⟩ := codeNoneS (C := C) (D := fun _ => False) (J := J) hw safe stack ip sp caller
      low hz
    exact ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,.inl ⟨_,r⟩,sh⟩⟩
  | some k =>
    obtain ⟨_,hk,_,z3⟩ := Direct.FamilyWait4.firstZombie_spec 16 0 k hz
    have st : stateAt (Direct.HighCert.mask w x).ram k = 3 :=
      (pfr.load (slot_notBelow stack (by omega))).symm.trans z3
    by_cases quiet : x.regs[2] = 0
    · obtain ⟨n,code⟩ := codeQuietS (C := C) (D := fun _ => False) (J := J) hw safe stack
        (by omega) ip sp caller low hz quiet
      exact ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,.inr (.inl ⟨k,_,by omega,st,r,
        pfr.mono fun _ h => h.1,backed.frame (pfr.mono fun _ hp =>
          Direct.FamilyWait4.range_away stack hp)⟩),sh⟩⟩
    · by_cases good : Direct.UserCopy.Access.result (Direct.HighCert.mask w x).ram true i
          x.regs[2] 4 = 0
      · obtain ⟨n,code⟩ := statusCopy (C := C) (J := J) hw safe stack (by omega) ip sp caller low hz
          quiet proc layout tree backed present good logJ ci
        exact ⟨n,code.weaken fun y ⟨z,⟨m,r,fm,bm⟩,sh⟩ => ⟨z,.inr (.inl ⟨k,m,by omega,st,r,fm,bm⟩),
          sh⟩⟩
      · obtain ⟨n,code⟩ := codeFailS (C := C) (J := J) hw safe stack
          (by omega) ip sp caller low hz quiet proc layout good ci
        exact ⟨n,code.weaken fun y ⟨z,⟨m,r,fm⟩,sh⟩ => ⟨z,.inr (.inr ⟨m,r,fm⟩),sh⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.ProcessWaitStatus
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open FamilyWait4 (Stack Below)
open ProcessPipeCall (target addressKeep)
open SlotModel.SysTransition (CodeCheck entryInputs statusBody targetSafe WithRx WaitKcS WaitDone waitTicksAtPairedS
  waitTicksPairedP slotStores_dma slotStores_nic)
open SlotModel.UserCopy.Bulk (slotStores)
open RunGuardCold.Fresh.VisitWait (BodyTick)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j : Nat} {ret S : Addr}

private def StatusEnd (w : InitialWorld) (e : PlatformEnv) (S : Addr) (i : Fin 16)
    (a : PlatformState) : Resume.Post := fun _ c =>
  ((True ∧ SlotModel.HighCert.TrapResult (fun _ => False) w e a
    (fun y => ∃ z, WaitDone S (HighCert.mask w (view a)) i z ∧ HighCert.Shadow w z y) c) ∧
      SysTransition.kernelCode c.cpu.CS) ∧ Attempt i a c

private abbrev StatusTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (C : Prop) : Check :=
  CodeCheck (fun _ => False) (slotStores true i) w e sig
    (WithRx (WaitKcS C (fun _ => False) (slotStores true i) w e sig))

private theorem journal (hw : valid w) (stack : Stack S)
    (tree : UserState.Tree (HighCert.mask w (view a)).ram i)
    (m : Ram) (fr : Frame (fun p => ¬ Below S p) (HighCert.mask w (view a)).ram m)
    (p : Addr) (v : UInt8) (log : HighCopy.RxLog m i (view a).regs[2] (S - 52) 4 p v) :
    target a.cpu.external i (view a).regs[2] 4 p v := by
  have tables : Frame (c6iMetalLayout.slotTables i).contains (HighCert.mask w (view a)).ram m := by
    apply fr.mono
    intro q hq
    have := UserState.slot_tables hq
    unfold Below
    rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega
  have actual : Frame (c6iMetalLayout.slotTables i).contains
      (HighCert.mask w (view a)).ram a.cpu.external :=
    (entryInputs (a := a) hw).mono fun _ hp => Inputs.tables (UserState.PageReads.slot hp).1
  obtain ⟨d,hd,mapped,_⟩ := log
  exact ⟨d,hd,(addressKeep tree actual).mp ((addressKeep tree tables).mpr mapped)⟩

private theorem statusPlan (hw : valid w) (he : EnvValid c6iMetalLayout e) (stack : Stack S)
    (ip : (view a).pc = 0x201c50) (sp : (view a).regs[4] = S)
    (caller : Inside Inputs ((view a).regs[7] + 0x2b4) 4)
    (word : memLoad (HighCert.mask w (view a)).ram S 64 = ret)
    (low : ret.toNat < 2^30) (ne : ret ≠ 0x201c50)
    (proc : (view a).regs[7] = Transport.proc KernelLinkMap.pinned i)
    (layout : UserMap.LayoutWords (HighCert.mask w (view a)).ram)
    (tree : UserState.Tree (HighCert.mask w (view a)).ram i)
    (backed : UserRun.SlotBacked (HighCert.mask w (view a)).ram i)
    (present : Present (HighCert.mask w (view a)).ram)
    (ready : SlotModel.HighCert.Ready w e a)
    (seg : SlotModel.Trap.Segments a) (kc : SysTransition.kernelCode a.cpu.CS)
    (hm : restricted w a.cpu.external)
    (root : i = 0 → ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0) :
    ∃ C m, 0 < m ∧ Resume.PlanCost e sig (BodyTick w e sig b C i) m j a (StatusEnd w e S i a) := by
  have safe := targetSafe (m := a.cpu.external) (i := i) (va := (view a).regs[2]) (n := 4) hw
  have raw (C : Prop) (ci : C → i ≠ 0) :
      ∃ m, 0 < m ∧ Resume.PlanCost e sig (StatusTick w e sig i C) m j a (StatusEnd w e S i a) := by
    obtain ⟨m,code⟩ := statusBody (e := e) (sig := sig) hw safe stack ip sp caller
      (by rw [word]; exact low) proc layout tree backed present (journal hw stack tree) ci
    have pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | pos
      · cases code with
        | done q =>
          obtain ⟨z,done,sh⟩ := q
          obtain ⟨_,_,r⟩ := done.returned
          exact (ne (word.symm.trans (r.pc.symm.trans (sh.pc.symm.trans ip)))).elim
      exact pos
    have path := SlotModel.SysTransition.followCodeXK (i := j) code (SlotModel.Trap.handler he)
      ready seg ⟨rfl,rfl,rfl,Frame.refl _⟩ (Frame.refl _) safe HighCert.Policy.none trivial
      WaitKcS.pause kc
    refine ⟨m,pos,(path.history.map (Q := StatusTick w e sig i C)
      fun _ _ _ _ _ hit => widen hit).weaken ?_⟩
    rintro l c ⟨steps,_,post⟩
    exact ⟨post,attempt hw stack steps post.1.2⟩
  by_cases zero : i = 0
  · obtain ⟨m,pos,run⟩ := raw False False.elim
    have tk := waitTicksPairedP b (run.map fun _ _ _ _ _ tick => CodeCheck.dropWait tick)
      hm (root zero) hw slotStores_dma (slotStores_nic hw)
    exact ⟨False,m,pos,(tk.map (Q := BodyTick w e sig b False i) fun _ _ _ _ _ hit =>
      ⟨hit.1,hit.2,fun h => (h zero).elim⟩).weaken fun out => out.1.2.2⟩
  obtain ⟨m,pos,run⟩ := raw True fun _ => zero
  have tk := waitTicksAtPairedS b run hm hw slotStores_dma (slotStores_nic hw)
  exact ⟨True,m,pos,(tk.map (Q := BodyTick w e sig b True i) fun _ _ _ _ _ hit =>
    ⟨CodeCheck.dropWait hit.1,hit.2,fun _ => WaitKcS.slotEdge hit.1.1.2.1 trivial⟩).weaken
      fun out => out.1.2.2⟩

private theorem statusFresh : FreshPlan := by
  intro w e sig b u i h atH hm root
  exact statusPlan (j := u) (sig := sig) (b := b) atH.world atH.env
    (.inl rfl) atH.pc atH.sp atH.caller atH.word (by decide) (by decide) atH.proc
    atH.layout atH.tree atH.backed atH.present atH.ready (.inl atH.kernel.segments)
    atH.kernel.cs hm root

open Kernel.Spec.Guarantees.Definitions
open SlotModel.Schedule (roundSlot retrySp)
open SlotModel.SysTransition (procWord maskRet waitParkReturn waitOriginAt)

private theorem statusRetry : RetryPlan := by
  intro w e sig b u ret idle first n flag k x j a h nr
  have hw : valid w := h.facts.boot.1
  have he : EnvValid c6iMetalLayout e := h.facts.boot.2.1
  have at₀ := h.atHandler
  have st := retrySp.choice idle
  have stack : Direct.FamilyWait4.Stack (retrySp idle) := .inr st
  have ip : (view a).pc = 0x201c50 := by
    have pc := at₀.pc
    rw [show procWord (roundSlot first n) (view x).ram 14 = 24 from nr] at pc
    exact pc
  have sh := Direct.HighCert.Shadow.masked w (view a)
  have low (p : Addr) (hp : p.toNat < 2^32) : ¬ w.inPayload 3 p := fun key => by
    rw [payload_iff hw] at key
    omega
  have mfr (P : Addr → Prop) (hp : ∀ p, P p → p.toNat < 2^32) :
      Frame P (view a).ram (Direct.HighCert.mask w (view a)).ram :=
    fun p q => (sh.mem p (low p (hp p q))).symm
  have retw := maskRet (a := a) hw st at₀.ret
  have caller : Inside Inputs ((view a).regs[7] + 0x2b4) 4 := by
    rw [at₀.proc]
    exact (Direct.ProcessRun.field_workspace (roundSlot first n) (off := 692) (n := 4)
      (by decide)).mono fun _ hp => .inl hp
  have layout : Direct.UserMap.LayoutWords (Direct.HighCert.mask w (view a)).ram :=
    h.facts.resources.words.1.frame (mfr _ fun p hp => by
      unfold Direct.UserMap.layoutArea Window at hp; omega)
  have tree : UserState.Tree (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.image.slots _).frame (mfr _ fun p hp => by
      have := UserState.pages_area _ p hp
      unfold BootPT.area at this; omega)
  have backed : UserRun.SlotBacked (Direct.HighCert.mask w (view a)).ram (roundSlot first n) :=
    (h.facts.common.memory.slots _).frame fun p hit =>
      (sh.mem p fun key => (UserRun.fixed_away (i := roundSlot first n) hw (.inr (.inl key))).1 hit).symm
  have present : Direct.Present (Direct.HighCert.mask w (view a)).ram := fun p hp => by
    rw [← sh.mem p (Direct.outside_payload hw 3 p (.inr (.inr hp)))]
    exact h.facts.ready.present p hp
  have kc : Direct.SysTransition.kernelCode a.cpu.CS := by
    rcases h.facts.origin with ⟨_,ks⟩ | ⟨_,_,ctx⟩
    · exact ks.cs
    · exact .inl ctx.cs
  have root (zero : roundSlot first n = 0) (v : Fin 16)
      (act : c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v) : v = 0 := by
    have active : Transport.active a 0 := by
      unfold Transport.active
      rw [h.kept.root]
      exact h.entry.activeZero zero
    exact Option.some.inj (act.symm.trans active)
  obtain ⟨C,m,pos,body⟩ := statusPlan (j := j) (sig := sig) (b := b) hw he stack ip at₀.spAt
    caller retw (by decide) (by decide) at₀.proc layout tree backed present
    (SlotModel.HighCert.Ready.ofImage h.facts.ready h.facts.image h.facts.resources.dma)
    h.facts.segments kc h.facts.available root
  have full := SlotModel.Schedule.carry_prior body.history h.facts.prior
  refine ⟨m,pos,(full.map fun _ _ _ _ _ hit => hit.paired.1.tick).weaken ?_⟩
  rintro l c ⟨⟨path,lo,⟨⟨⟨_,res⟩,cs⟩,ans⟩⟩,prior⟩
  exact ⟨waitParkReturn h (path.map fun _ _ _ _ _ hit => hit.paired.1.tick) lo res prior
    (SlotModel.SysTransition.ParkRich.mxcsr (path.map fun _ _ _ _ _ hit => hit.paired.1))
    (waitOriginAt h res cs),ans⟩

end Kernel.Proofs.Direct.ProcessWaitStatus

namespace Harness.Proofs.ProcessWorkspace.StartView
open Harness.Spec.Runtime JobChannel.HTTPS.Agent Kernel.Spec.Guarantees Kernel.Proofs.Direct

theorem nonFileWaitFrame : AfterStart fun r k n =>
    ∀ i j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state i j l →
      ProcessView.Call large r.state i j → ProcessView.Registers r.state j l →
      ¬ ProcessView.Files.Number (r.state j) i → ProcessView.nr r.state j = 24 →
      ProcessView.Frame i (r.state j) (r.state l) (ProcessView.output (r.state j) i) := by
  intro r _ _ k n _ cov i j l _ hi next call _ _ nr
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have issued : ProcessView.Call pin r.state i j := by
    rw [pin_eq_pinned]
    exact call
  exact ProcessWaitStatus.frameOfPlans Harness.Proofs.Headline.closeLaunchAtBoot.1
    ProcessWaitStatus.statusFresh ProcessWaitStatus.statusRetry boot (cov.mono hi) next issued nr

end Harness.Proofs.ProcessWorkspace.StartView
