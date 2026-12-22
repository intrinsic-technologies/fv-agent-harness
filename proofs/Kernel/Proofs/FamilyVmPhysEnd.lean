import Kernel.Proofs.FamilyVmPhysParts
import Kernel.Proofs.FamilyVmUnmapQueueKeep
import Kernel.Proofs.VisitPidLocal
import Kernel.Proofs.FamilyVmPhysLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotMap
open Kernel.Proofs.Direct.Assembly
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick LaterUser UserResources PeerState PeerImage)
open Kernel.Proofs.Direct.ProcessRun (RoleBytes role_inside field_nat field_load fieldAddr entryAddr)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall AnswerWords GuardBytes
  PidStep slotNum current_load same_current OutsideCall raxCell rax_field AtSchedule Reply stateCell state_field)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall MappedPost offHuge hugeEntry hugeSlice)
open Kernel.Proofs.Direct.UserAlloc (BrkBounds cursor2M cursor2M_nat hugeUp_nat huge_aligned kept brkArea
  cursor4K cursor4K_nat HugeCaller HugeReturned)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.UserMap (LayoutWords layoutArea count_nat current MapCaller ReloadEvent)
open Kernel.Spec.PageTable (hugeBytes hugePageSize)
open SlotModel.UserAlloc.Brk (allowed)
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev KB (i : Fin 16) (p : Addr) : Prop := BrkKeep i p

abbrev KU (i : Fin 16) (p : Addr) : Prop := OutsideCall i p ∧ Unmap.safe i p ∧ offResult i p ∧ Inputs p

def MemEnd (K : Fin 16 → Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) : Resume.Post := fun l y =>
  Assembly.Slice.AnswerStop w e sig b j i l y ∧ Transfer (traceWith e sig b) j l ∧ y.cpu.CPL = 0 ∧
    SlotModel.Schedule.stateWord y.cpu.external i = 1 ∧
    Frame RoleBytes (traceWith e sig b j).cpu.external y.cpu.external ∧
    (∀ P : Addr → Prop, (∀ q, P q → K i q) →
      Frame P (traceWith e sig b j).cpu.external y.cpu.external) ∧
    Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l y ∧
    ∃ r, AnswerWords i (view (traceWith e sig b (j+1))) r y.cpu.external

def MemRow (K : Fin 16 → Addr → Prop) (accepts : Assembly.Slice.RowTest) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry VisitInvariant w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b k i) (k+1) (traceWith e sig b (k+1))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

theorem brkGrowEnd : MemRow KB (fun r i s k => r = 18 ∧ BrkGrows i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 18 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 183) (fun o =>
    (Phys.Framed.brkRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,req0,mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd18 : SysTransition.Handler y 18 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 18 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd18
    have words := handlerWords18 fresh hd18
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
    have dmaA : FlowCert.DmaBacked a.cpu.external := (BootLayout.resourcePidSpan hw io.1 io.2 pre).2
    have dmaC : FlowCert.DmaBacked c.cpu.external :=
      dmaSpan (model := a) (hist.map fun _ _ _ _ _ h => histStepVm (model := a) h) dmaA
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨m,body⟩ := pgrowBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
      (arenaOf src ent.frame) bb ((entryGrows ent).mpr gr) dmaC mem
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PGrowTick.checked hw hit)
      (fun cov span' edge hit => PGrowTick.visitEffects hb edge hit fun z => by
        obtain ⟨j',nr',req⟩ : ∃ j' nr', Transport.request FsRun.lm pin (traceWith e sig b) j' l nr' :=
          ⟨_,_,req0 z⟩
        exact ⟨j',nr',RunGuardCold.Fresh.VisitRead.requestSpan cut.covered rfl req span' fun hit => PGrowTick.keep hw hit⟩)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,_,bspan,blen,seld,_,dd,dmad,okd,z,posted,mz⟩
    have vm : Span e sig (PGrowAll w e sig b i) k a l' d :=
      (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pgrowReadyX (fun edge h => PGrowAll.edge hw edge h)
      (fun h => PGrowAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) dmad r words okd posted mz bb
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+183+m,by omega,plan⟩

theorem brkNoGrowEnd : MemRow KB (fun r i s k => r = 18 ∧ BrkNoGrow i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,ng⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 18 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 183) (fun o =>
    (Phys.Framed.brkRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,_,_,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd18 : SysTransition.Handler y 18 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 18 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd18
    have words := handlerWords18 fresh hd18
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨m,body⟩ := pbrkBody (k := l) (sig := sig) call.env sel r mt ent.selected.image
      (arenaOf src ent.frame) bb (fun g => ng ((entryGrows ent).mp g))
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PBrkTick.checked hw hit) (fun _ _ edge hit => PBrkTick.visitEffects hb edge hit)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,_,bspan,blen,seld,_,dd,z,posted,mz⟩
    have vm : Span e sig (VmLog w e sig b) k a l' d :=
      (hist.map fun _ _ _ _ _ h => histStepVm (model := b) h).trans
        (bspan.map fun _ _ _ _ _ h => PBrkTick.vm (model := b) h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pbrkReadyX entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) r words posted mz
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+183+m,by omega,plan⟩

theorem brkEnd : MemRow KB (fun r _ _ _ => r = 18) := by
  intro w e sig b j i n ip entry call ok
  by_cases gr : BrkGrows i (traceWith e sig b) j
  · exact brkGrowEnd entry call ⟨ok,gr⟩
  · exact brkNoGrowEnd entry call ⟨ok,gr⟩

theorem returnedEnd {N cost : Nat} (big : 183 ≤ cost) (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = N)
    (nr : regRax (traceWith e sig b j).cpu = bump N)
    (away : regRax (traceWith e sig b j).cpu ≠ 34 ∧ regRax (traceWith e sig b j).cpu ≠ 35 ∧ regRax (traceWith e sig b j).cpu ≠ 36)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y N 0x200cae u))
    (handWords : ∀ {x y u : View}, SysTransition.Fresh i x y → SysTransition.Handler y N 0x200cae u →
      ∀ q, q < 22 → WordAt u.ram (cell (procTF i) q) (SysTransition.trapWord x.regs q))
    (body : ∀ {k a u}, AtDispatchEntry w e sig b j i ip k a → Started i N (view a) u →
      ∃ m v, v ≠ KernelObjects.Dispatch.kBlock ∧ PRRun i m u (Unmap.Returned i u v)) :
    PhysicalPlan VisitInvariant w e sig b (MemEnd KU w e sig b j i) (j+1) (traceWith e sig b (j+1)) := by
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := cost) (fun o =>
    (route o).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr0]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KU w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,_,_,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hdN : SysTransition.Handler y N 0x200cae x := by
      rw [nr0] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i N (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hdN
    have words := handWords fresh hdN
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    obtain ⟨n',v,nbv,run⟩ := body ent r
    obtain ⟨m,body⟩ := preturnedBody (k := l) (sig := sig) call.env sel r mt ent.selected.image run nbv
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PBrkTick.checked hw hit) (fun _ _ edge hit => PBrkTick.visitEffects hb edge hit)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,plen,bspan,seld,_,dd,sch⟩
    have vm : Span e sig (VmLog w e sig b) k a l' d :=
      (hist.map fun _ _ _ _ _ h => histStepVm (model := b) h).trans
        (bspan.map fun _ _ _ _ _ h => PBrkTick.vm (model := b) h)
    have path : Span e sig (ReloadEvent w e sig) k a l' d := vm.map fun _ _ _ _ _ h => h.step.1
    have um := scheduledAny sch r
    obtain ⟨ready,roles,tf,keep,guarded,answerWords⟩ := pmunmapReadyX entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) um (scheduledWords words sch) (o.guards.trans um.guards)
      (ReloadEvent.priorBlock path) (ReloadEvent.tables path)
    exact ⟨⟨_,ready⟩,NetRun.DenialVisit.Memory.transferTF src away
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+cost+m,by omega,plan⟩

theorem mmapReturnedEnd (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (body : ∀ {k a u}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      ∃ m v, v ≠ KernelObjects.Dispatch.kBlock ∧ PRRun i m u (Unmap.Returned i u v)) :
    PhysicalPlan VisitInvariant w e sig b (MemEnd KU w e sig b j i) (j+1) (traceWith e sig b (j+1)) := by
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  exact returnedEnd (cost := 185) (by decide) entry call nr0 nr (by rw [nr]; decide)
    (fun o => Phys.Framed.mmapRouted o nr) (fun f hd => handlerWords19 f hd) body

theorem misalignedEnd :
    MemRow KU (fun r _ s k => r = 19 ∧ MmapMisaligned s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedEnd entry call ok.1 fun ent r => ⟨_,_,einvalFree,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapMisaligned hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2)⟩

theorem outsideEnd :
    MemRow KU (fun r _ s k => r = 19 ∧ MmapOutside s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedEnd entry call ok.1 fun ent r => ⟨_,_,enomem_ne,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapOutside hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2)⟩

theorem tooLongEnd :
    MemRow KU (fun r _ s k => r = 19 ∧ MmapTooLong s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedEnd entry call ok.1 fun ent r => ⟨_,_,enomem_ne,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapTooLong hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2.1)
      (by rw [r.first,r.second,(entryArgs ent).1,(entryArgs ent).2.1]; exact ok.2.2.2.2)⟩

theorem hugeReturnedEnd {v : Addr} {cost : Nat} (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (h : MmapHighFixed (traceWith e sig b) j)
    (br : ∀ {k a} {u y : View}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      HugeBack u (bump (hugeBytes i)) y → Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v))
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    PhysicalPlan VisitInvariant w e sig b (MemEnd KU w e sig b j i) (j+1) (traceWith e sig b (j+1)) := by
  refine mmapReturnedEnd entry call nr0 fun {k a u} ent r => ?_
  obtain ⟨di,si,fl⟩ := entryArgs ent
  have ar := arenaOf entry.src ent.frame
  have len : (view a).regs[6] ≠ 0 := by rw [si]; exact h.1
  have anon : (view a).regs[10].setWidth 32 &&& 0x20#32 ≠ 0 := by rw [fl]; exact h.2.1
  by_cases big : (0x1fffff#64 : Addr).toNat < (regRsi (traceWith e sig b j).cpu).toNat
  · exact ⟨_,_,nb,phugeJ r ar len anon
      (fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighBig hp (by rw [r.first,di]; exact h.2.2.2)
        (by rw [r.second,si]; exact big)) (fun hb => br ent r hb)⟩
  · exact ⟨_,_,nb,phugeJ r ar len anon
      (fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighSmall hp (by rw [r.first,di]; exact h.2.2.2)
        (by rw [r.second,si]; exact big) (by rw [(r.extra rfl).1,fl]; exact h.2.2.1))
      (fun hb => br ent r hb)⟩

theorem hugeMisalignedEnd :
    MemRow KU (fun r _ s k => r = 19 ∧ HugeMisaligned s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedEnd entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeMisaligned hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2)) einvalFree

theorem hugeAboveEnd :
    MemRow KU (fun r i s k => r = 19 ∧ HugeAbove i s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedEnd entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeAbove hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2)) enomem_ne

theorem hugeTooLongEnd :
    MemRow KU (fun r i s k => r = 19 ∧ HugeTooLong i s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedEnd entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeTooLong hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2.1)
      (by rw [r.first,r.second,(entryArgs ent).1,(entryArgs ent).2.1]; exact ok.2.2.2.2)) enomem_ne

theorem freeHugeReturnedEnd {v : Addr} {cost : Nat} (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (h : MmapFreeBig (traceWith e sig b) j)
    (br : ∀ {k a} {u y : View}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      HugeBack u (bump (hugeBytes i)) y → Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v))
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    PhysicalPlan VisitInvariant w e sig b (MemEnd KU w e sig b j i) (j+1) (traceWith e sig b (j+1)) := by
  refine mmapReturnedEnd entry call nr0 fun {k a u} ent r => ?_
  obtain ⟨di,si,fl⟩ := entryArgs ent
  have ar := arenaOf entry.src ent.frame
  have len : (view a).regs[6] ≠ 0 := by rw [si]; exact h.1
  have anon : (view a).regs[10].setWidth 32 &&& 0x20#32 ≠ 0 := by rw [fl]; exact h.2.1
  by_cases lo : regRdi (traceWith e sig b j).cpu >>> 33 = 0
  · exact ⟨_,_,nb,phugeJ r ar len anon
      (fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapLowBig hp (by rw [r.first,di]; exact lo)
        (by rw [(r.extra rfl).1,fl]; exact h.2.2.1) (by rw [r.second,si]; exact h.2.2.2))
      (fun hb => br ent r hb)⟩
  · exact ⟨_,_,nb,phugeJ r ar len anon
      (fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighBig hp (by rw [r.first,di]; exact lo)
        (by rw [r.second,si]; exact h.2.2.2)) (fun hb => br ent r hb)⟩

theorem hugeShortEnd :
    MemRow KU (fun r i s k => r = 19 ∧ HugeShort i s k) := by
  intro w e sig b j i n ip entry call ok
  exact freeHugeReturnedEnd entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeShort hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.second,(entryArgs ent).2.1]; exact ok.2.2)) enomem_ne

theorem hugeEmptyEnd :
    MemRow KU (fun r i s k => r = 19 ∧ HugeEmpty i s k) := by
  intro w e sig b j i n ip entry call ok
  exact freeHugeReturnedEnd entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeEmpty hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.second,(entryArgs ent).2.1]; exact ok.2.2.1) ok.2.2.2) enomem_ne

theorem smallEnd  : MemRow KB (fun r _ s k => r = 19 ∧ MmapFixedFits s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) (fun o =>
    (Phys.Framed.mmapRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,req0,mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd19 : SysTransition.Handler y 19 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 19 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd19
    have words := handlerWords19 fresh hd19
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
    have dmaA : FlowCert.DmaBacked a.cpu.external := (BootLayout.resourcePidSpan hw io.1 io.2 pre).2
    have dmaC : FlowCert.DmaBacked c.cpu.external :=
      dmaSpan (model := a) (hist.map fun _ _ _ _ _ h => histStepVm (model := a) h) dmaA
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨di,si,fl⟩ := entryArgs ent
    obtain ⟨⟨h1,h2,h3,h4⟩,al,ins,fits,ix,st,va,fin,lt,hs⟩ := gr
    have ff : FixedFits (view a) ix st :=
      ⟨by rw [si]; exact h1,by rw [fl]; exact h2,by rw [fl]; exact h3,by rw [di]; exact h4,
        by rw [di]; exact al,by rw [di]; exact ins,by rw [di,si]; exact fits,by rw [di]; exact va,
        by rw [di,si]; exact fin,lt,hs⟩
    obtain ⟨m,body⟩ := psmallBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
      ent.selected.image (arenaOf src ent.frame) dmaC mem ff
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PMmapTick.checked hw hit)
      (fun cov span' edge hit => PMmapTick.visitEffects hb edge hit fun z => by
        obtain ⟨j',nr',req⟩ : ∃ j' nr', Transport.request FsRun.lm pin (traceWith e sig b) j' l nr' :=
          ⟨_,_,req0 z⟩
        exact ⟨j',nr',RunGuardCold.Fresh.VisitRead.requestSpan cut.covered rfl req span'
          fun hit => PMmapTick.keep hw hit⟩)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,plen,bspan,seld,_,dd,dmad,z,posted,mz⟩
    have vm : Span e sig (PMmapAll w e sig b i) k a l' d :=
      (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pmmapReadyX (fun edge h => PMmapAll.edge hw edge h)
      (fun h => PMmapAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) dmad r words posted mz bb
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+185+m,by omega,plan⟩

theorem hugeAllocEnd  : MemRow KB (fun r i s k => r = 19 ∧ MmapHugeFits i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) (fun o =>
    (Phys.Framed.mmapRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,req0,mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd19 : SysTransition.Handler y 19 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 19 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd19
    have words := handlerWords19 fresh hd19
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
    have dmaA : FlowCert.DmaBacked a.cpu.external := (BootLayout.resourcePidSpan hw io.1 io.2 pre).2
    have dmaC : FlowCert.DmaBacked c.cpu.external :=
      dmaSpan (model := a) (hist.map fun _ _ _ _ _ h => histStepVm (model := a) h) dmaA
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨di,si,fl⟩ := entryArgs ent
    obtain ⟨hh,al,gt,fits,ix,st,va,fin,lt,hs⟩ := gr
    have hf : HugeFits i (view a) ix st :=
      ⟨by rw [si]; exact hh.1,by rw [fl]; exact hh.2.1,by rw [fl]; exact hh.2.2.1,by rw [di]; exact al,
        by rw [di]; exact gt,by rw [di,si]; exact fits,by rw [di]; exact va,by rw [di,si]; exact fin,lt,hs⟩
    have big0 : ∃ ec, ∀ {y : View}, MmapPro x y → Registry.PC.PhysicalJournal.Cert ec y (MmapHugeAt x) := by
      by_cases big : (0x1fffff#64 : Addr).toNat < (regRsi (traceWith e sig b j).cpu).toNat
      · exact ⟨3,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighBig hp
          (by rw [r.first,di]; exact hh.2.2.2) (by rw [r.second,si]; exact big)⟩
      · exact ⟨5,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighSmall hp
          (by rw [r.first,di]; exact hh.2.2.2) (by rw [r.second,si]; exact big)
          (by rw [(r.extra rfl).1,fl]; exact hh.2.2.1)⟩
    obtain ⟨ec,hentry⟩ := big0
    obtain ⟨m,body⟩ := phugeBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
      ent.selected.image (arenaOf src ent.frame) dmaC mem hf hentry
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PMmapTick.checked hw hit)
      (fun cov span' edge hit => PMmapTick.visitEffects hb edge hit fun z => by
        obtain ⟨j',nr',req⟩ : ∃ j' nr', Transport.request FsRun.lm pin (traceWith e sig b) j' l nr' :=
          ⟨_,_,req0 z⟩
        exact ⟨j',nr',RunGuardCold.Fresh.VisitRead.requestSpan cut.covered rfl req span'
          fun hit => PMmapTick.keep hw hit⟩)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,plen,bspan,seld,_,dd,dmad,z,posted,mz⟩
    have vm : Span e sig (PMmapAll w e sig b i) k a l' d :=
      (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pmmapReadyX (fun edge h => PMmapAll.edge hw edge h)
      (fun h => PMmapAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) dmad r words posted mz bb
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+185+m,by omega,plan⟩

theorem freeAllocEnd  : MemRow KB (fun r i s k => r = 19 ∧ MmapFreeFits i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) (fun o =>
    (Phys.Framed.mmapRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,req0,mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd19 : SysTransition.Handler y 19 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 19 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd19
    have words := handlerWords19 fresh hd19
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
    have dmaA : FlowCert.DmaBacked a.cpu.external := (BootLayout.resourcePidSpan hw io.1 io.2 pre).2
    have dmaC : FlowCert.DmaBacked c.cpu.external :=
      dmaSpan (model := a) (hist.map fun _ _ _ _ _ h => histStepVm (model := a) h) dmaA
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨di,si,fl⟩ := entryArgs ent
    obtain ⟨hh,fit,room⟩ := gr
    have hf : FreeFits i (view a) :=
      ⟨by rw [si]; exact hh.1,by rw [fl]; exact hh.2.1,by rw [fl]; exact hh.2.2.1,by rw [si]; exact hh.2.2.2,
        by rw [si]; exact fit,room⟩
    have big0 : ∃ ec, ∀ {y : View}, MmapPro x y → Registry.PC.PhysicalJournal.Cert ec y (MmapHugeAt x) := by
      by_cases lo : regRdi (traceWith e sig b j).cpu >>> 33 = 0
      · exact ⟨5,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapLowBig hp (by rw [r.first,di]; exact lo)
          (by rw [(r.extra rfl).1,fl]; exact hh.2.2.1) (by rw [r.second,si]; exact hh.2.2.2)⟩
      · exact ⟨3,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapHighBig hp (by rw [r.first,di]; exact lo)
          (by rw [r.second,si]; exact hh.2.2.2)⟩
    obtain ⟨ec,hentry⟩ := big0
    obtain ⟨m,body⟩ := pfreeBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
      ent.selected.image (arenaOf src ent.frame) dmaC mem hf hentry
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PMmapTick.checked hw hit)
      (fun cov span' edge hit => PMmapTick.visitEffects hb edge hit fun z => by
        obtain ⟨j',nr',req⟩ : ∃ j' nr', Transport.request FsRun.lm pin (traceWith e sig b) j' l nr' :=
          ⟨_,_,req0 z⟩
        exact ⟨j',nr',RunGuardCold.Fresh.VisitRead.requestSpan cut.covered rfl req span'
          fun hit => PMmapTick.keep hw hit⟩)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,plen,bspan,seld,_,dd,dmad,z,v,posted,mz⟩
    have vm : Span e sig (PMmapAll w e sig b i) k a l' d :=
      (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pmmapReadyX (fun edge h => PMmapAll.edge hw edge h)
      (fun h => PMmapAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) dmad r words posted mz bb
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+185+m,by omega,plan⟩

theorem pageAllocEnd  : MemRow KB (fun r _ s k => r = 19 ∧ MmapPageFree s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨c0,head⟩ := RunGuardCold.Fresh.VisitRead.entryPlan entry call (cost := 185) (fun o =>
    (Phys.Framed.mmapRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := fun l' d =>
      MemEnd KB w e sig b j i l' d) head.history
    (fun {l c} post => by
    obtain ⟨span,_,req0,mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩ := post
    have hd19 : SysTransition.Handler y 19 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨dev,reg⟩ := RunGuardCold.Fresh.VisitRead.handlerDevice entry call pre ent hist fresh hd mt
    have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
    have o := ent.origin
    have r : Started i 19 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd19
    have words := handlerWords19 fresh hd19
    have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
    have bounds := src.resources.brk i (.inl src.user.runnable)
    have io := BootLayout.resourceIssued src.resources.io src.resources.dma call
    have dmaA : FlowCert.DmaBacked a.cpu.external := (BootLayout.resourcePidSpan hw io.1 io.2 pre).2
    have dmaC : FlowCert.DmaBacked c.cpu.external :=
      dmaSpan (model := a) (hist.map fun _ _ _ _ _ h => histStepVm (model := a) h) dmaA
    have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
    obtain ⟨di,si,fl⟩ := entryArgs ent
    obtain ⟨h1,h2,h3,h4⟩ := gr
    have small : (view a).regs[6].toNat ≤ 0x1fffff := by
      rw [si]
      have := h4
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hf : PageFree (view a) :=
      ⟨by rw [si]; exact h1,by rw [fl]; exact h2,by rw [fl]; exact h3,small⟩
    have big0 : ∃ ec, ∀ {y : View}, MmapPro x y → Registry.PC.PhysicalJournal.Cert ec y (MmapPageAt x) := by
      by_cases lo : regRdi (traceWith e sig b j).cpu >>> 33 = 0
      · exact ⟨7,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapPageLow hp (by rw [r.first,di]; exact lo)
          (by rw [r.second,si]; exact h4) (by rw [(r.extra rfl).1,fl]; exact h3)⟩
      · exact ⟨5,fun hp => Registry.PC.PhysicalJournal.Checked.Vm.mmapPageHigh hp (by rw [r.first,di]; exact lo)
          (by rw [r.second,si]; exact h4) (by rw [(r.extra rfl).1,fl]; exact h3)⟩
    obtain ⟨ec,hentry⟩ := big0
    obtain ⟨m,body⟩ := ppageBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
      ent.selected.image (arenaOf src ent.frame) dmaC mem hf hentry
    have cut := entry.cut span
    have atL := cut.actual
    subst atL
    have cal := (cut.extra ⟨j,cut.order,seen⟩).calibrated
    have lifted := passivePlan cut.boot cut.covered dev reg cut.balance cal cut.held body
      (fun hit => PMmapTick.checked hw hit)
      (fun cov span' edge hit => PMmapTick.visitEffects hb edge hit fun z => by
        obtain ⟨j',nr',req⟩ : ∃ j' nr', Transport.request FsRun.lm pin (traceWith e sig b) j' l nr' :=
          ⟨_,_,req0 z⟩
        exact ⟨j',nr',RunGuardCold.Fresh.VisitRead.requestSpan cut.covered rfl req span'
          fun hit => PMmapTick.keep hw hit⟩)
    refine ⟨m,lifted.history.weaken ?_⟩
    rintro l' d ⟨ptail,plen,bspan,seld,_,dd,dmad,z,v,posted,mz⟩
    have vm : Span e sig (PMmapAll w e sig b i) k a l' d :=
      (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
    obtain ⟨ans,roles,tf,keep,guarded,answerWords⟩ := pmmapReadyX (fun edge h => PMmapAll.edge hw edge h)
      (fun h => PMmapAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
      (dk.trans dd) dmad r words posted mz bb
    obtain ⟨rv,ready⟩ := ans
    exact ⟨⟨rv,ready⟩,NetRun.DenialVisit.Memory.transferTF src (by rw [nr]; decide)
      (entry.cut (span.trans ptail)).actual ready.selected.ready.core.priv roles tf,ready.selected.ready.core.priv,ready.runnable,roles,keep,guarded,answerWords⟩)
  exact ⟨c0+185+m,by omega,plan⟩

theorem munmapEnd : MemRow KU (fun r _ _ _ => r = 20) := by
  intro w e sig b j i n ip entry call nr0
  have nr : regRax (traceWith e sig b j).cpu = 20 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  exact returnedEnd (cost := 183) (by decide) entry call nr0 nr (by rw [nr]; decide)
    (fun o => Phys.Framed.munmapRouted o nr) (fun f hd => handlerWords f hd)
    fun ent r => ⟨_,_,munmap_nonblocking _ _ _,pmunmapRunJ r.pc r.proc r.sp r.ret
      (r.arena (arenaOf entry.src ent.frame))⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
