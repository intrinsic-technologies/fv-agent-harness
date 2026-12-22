import Kernel.Proofs.ProcessSwitchImageVmPeer
import Kernel.Proofs.ProcessSwitchImageVmArch
import Kernel.Proofs.VisitReadFreshEntry
import Kernel.Proofs.FamilyVmPhysMemoryHead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k l n cost : Nat} {i : Fin 16} {ip : Addr}

theorem vmEntryPlan (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae u)) :
    ∃ c0, Resume.PlanCost e sig VmImage.Tick (c0+cost) (j+1)
      (traceWith e sig b (j+1)) (fun l c =>
        restricted w c.cpu.external ∧
        ∃ k a, Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
        SysTransition.AtDispatchEntry w e sig b j i ip k a ∧
        Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c ∧ k + cost ≤ l ∧
        SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept a c ∧ SlotModel.DataKept a c ∧
        ∃ x y, SysTransition.Fresh i (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae x ∧
          Matches x (view c)) := by
  obtain ⟨c0,_,first⟩ := call.entryDriverChecked
  have hb := entry.here.boot
  refine ⟨c0,?_⟩
  refine (first.history.map (Q := VmImage.Tick)
    fun _ _ _ _ _ hit => VmImage.Tick.pid hb.1 (.inl hit.1.1)).bind ?_
  rintro k a ⟨pre0,_,ent⟩
  have pre := pre0.map (Q := SysTransition.PidStep w e sig)
    fun _ _ _ _ _ hit => Or.inl hit.1.1
  have path := Registry.PC.Avoid.followOther (sig := sig) (i := k)
    (Widen.input SysTransition.History.protectedInput) (kernelHandler call.env)
    ent.selected.ready ent.selected.kernel
    (SlotModel.FsRun.FamilyFiles.fileLeaf (route ent.origin)) (.refl _)
  refine (path.history.map (Q := VmImage.Tick) fun _ _ _ _ _ hit =>
    VmImage.Tick.files (Leaf.original hit).1.kernel.priv.1
      ((Leaf.original hit).1.frame.mono fun _ hp => .inr hp)).weaken ?_
  rintro l c ⟨wide,lo,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩
  have hist := wide.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ hit => Leaf.original hit
  have trace := (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ s => Or.inl s).trans
    (hist.map fun _ _ _ _ _ s => Or.inr (Or.inl s))
  have hm := trace.fold (fun _ z => restricted w z.cpu.external) entry.here.restricted
    fun _ _ _ _ prev _ hit => prev.frame ((hit.park hb.1).1.1.step.frame.mono fun _ hp => .inr (.inr hp))
  exact ⟨hm,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Peer
open Kernel.Proofs.Direct.ProcessSwitch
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
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Row (accepts : Assembly.Slice.RowTest) : Prop :=
  ∀ {w e sig b k i n ip}, PhysicalEntry LiveQueueVisits w e sig b k i → IssuedCall w e sig b k i n ip →
    accepts (regRax (traceWith e sig b k).cpu).toNat i (traceWith e sig b) k →
    VmImage.Plan w e sig b k i

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j n : Nat} {i : Fin 16} {ip : Addr}

theorem brkGrowPeer : Row (fun r i s k => r = 18 ∧ BrkGrows i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,gr⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 18 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨_,head⟩ := RunGuardCold.Fresh.VisitRead.vmEntryPlan entry call (cost := 183) (fun o =>
    (Phys.Framed.brkRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  refine head.plan.bind ?_
  rintro l c ⟨mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hd18 : SysTransition.Handler y 18 0x200cae x := by
    rw [nr] at hd
    exact hd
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
  obtain ⟨_,body⟩ := pgrowBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
    (arenaOf src ent.frame) bb ((entryGrows ent).mpr gr) dmaC mem
  apply (body.plan.map (Q := VmImage.Tick) fun _ _ _ _ edge h =>
    (grow (model := b) (i := i) hw edge (.inr h)).tick).weaken
  rintro l' d ⟨bspan,blen,seld,_,dd,dmad,okd,z,posted,mz⟩
  have vm : Span e sig (PGrowAll w e sig b i) k a l' d :=
    (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
  obtain ⟨ans,roles,_,keep,_,_⟩ := pgrowReadyX (fun edge h => PGrowAll.edge hw edge h)
    (fun h => PGrowAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
    (dk.trans dd) dmad r words okd posted mz bb
  obtain ⟨_,ready⟩ := ans
  exact finish (K := KB) entry call pre (vm.map fun _ _ _ _ edge h =>
    grow hw edge h) ready roles keep (fun ne h => contextB ne h) (fun ne h => pageB ne h)

theorem brkNoGrowPeer : Row (fun r i s k => r = 18 ∧ BrkNoGrow i s k) := by
  intro w e sig b j i n ip entry call ok
  obtain ⟨nr0,ng⟩ := ok
  have nr : regRax (traceWith e sig b j).cpu = 18 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨_,head⟩ := RunGuardCold.Fresh.VisitRead.vmEntryPlan entry call (cost := 183) (fun o =>
    (Phys.Framed.brkRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  refine head.plan.bind ?_
  rintro l c ⟨_,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hd18 : SysTransition.Handler y 18 0x200cae x := by
    rw [nr] at hd
    exact hd
  have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
  have o := ent.origin
  have r : Started i 18 (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hd18
  have words := handlerWords18 fresh hd18
  have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
  have bounds := src.resources.brk i (.inl src.user.runnable)
  have bb : BrkBounds a.cpu.external i := bounds.frame (ent.frame.mono fun _ h => brkAreaInput h)
  obtain ⟨_,body⟩ := pbrkBody (k := l) (sig := sig) call.env sel r mt ent.selected.image
    (arenaOf src ent.frame) bb (fun g => ng ((entryGrows ent).mp g))
  apply (body.plan.map (Q := VmImage.Tick) fun _ _ _ _ edge h =>
    (plain i hw edge (PBrkTick.vm (model := b) h)).tick).weaken
  rintro l' d ⟨bspan,blen,seld,_,dd,z,posted,mz⟩
  have vm : Span e sig (VmLog w e sig b) k a l' d :=
    (hist.map fun _ _ _ _ _ h => histStepVm (model := b) h).trans
      (bspan.map fun _ _ _ _ _ h => PBrkTick.vm (model := b) h)
  obtain ⟨ans,roles,_,keep,_,_⟩ := pbrkReadyX entry.here src chk call pre lo1 ent vm (by omega) seld
    (dk.trans dd) r words posted mz
  obtain ⟨_,ready⟩ := ans
  exact finish (K := KB) entry call pre (vm.map fun _ _ _ _ edge h =>
    plain i hw edge h) ready roles keep (fun ne h => contextB ne h) (fun ne h => pageB ne h)

theorem brkPeer : Row (fun r _ _ _ => r = 18) := by
  intro w e sig b j i n ip entry call ok
  by_cases gr : BrkGrows i (traceWith e sig b) j
  · exact brkGrowPeer entry call ⟨ok,gr⟩
  · exact brkNoGrowPeer entry call ⟨ok,gr⟩

theorem returnedPeer {N cost : Nat} (big : 183 ≤ cost) (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = N)
    (nr : regRax (traceWith e sig b j).cpu = bump N)
    (route : ∀ {x : View}, SysTransition.Origin (traceWith e sig b) j i ip x →
      SysTransition.Driver.Framed.Safe.Proof cost x (fun u => ∃ y, SysTransition.Fresh i x y ∧
        SysTransition.Handler y N 0x200cae u))
    (handWords : ∀ {x y u : View}, SysTransition.Fresh i x y → SysTransition.Handler y N 0x200cae u →
      ∀ q, q < 22 → WordAt u.ram (cell (procTF i) q) (SysTransition.trapWord x.regs q))
    (body : ∀ {k a u}, AtDispatchEntry w e sig b j i ip k a → Started i N (view a) u →
      ∃ m v, v ≠ KernelObjects.Dispatch.kBlock ∧ PRRun i m u (Unmap.Returned i u v)) :
    VmImage.Plan w e sig b j i := by
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨_,head⟩ := RunGuardCold.Fresh.VisitRead.vmEntryPlan entry call (cost := cost) (fun o =>
    (route o).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr0]; exact hd⟩)
  refine head.plan.bind ?_
  rintro l c ⟨_,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hdN : SysTransition.Handler y N 0x200cae x := by
    rw [nr0] at hd
    exact hd
  have sel := handlerSelected ent hist rd kc kp dk fresh hd mt
  have o := ent.origin
  have r : Started i N (view a) x := started o fresh ((fresh.user _ o.regs).1.trans nr) hdN
  have words := handWords fresh hdN
  have lo1 : j+1 ≤ k := SlotModel.FaultDispatch.RolesCut.span_le pre
  obtain ⟨n',v,nbv,run⟩ := body ent r
  obtain ⟨_,body⟩ := preturnedBody (k := l) (sig := sig) call.env sel r mt ent.selected.image run nbv
  apply (body.plan.map (Q := VmImage.Tick) fun _ _ _ _ edge h =>
    (plain i hw edge (PBrkTick.vm (model := b) h)).tick).weaken
  rintro l' d ⟨bspan,seld,_,dd,sch⟩
  have elapsed : l ≤ l' := SlotModel.FaultDispatch.RolesCut.span_le bspan
  have vm : Span e sig (VmLog w e sig b) k a l' d :=
    (hist.map fun _ _ _ _ _ h => histStepVm (model := b) h).trans
      (bspan.map fun _ _ _ _ _ h => PBrkTick.vm (model := b) h)
  have path : Span e sig (ReloadEvent w e sig) k a l' d := vm.map fun _ _ _ _ _ h => h.step.1
  have um := scheduledAny sch r
  obtain ⟨ready,roles,_,keep,_,_⟩ := pmunmapReadyX entry.here src chk call pre lo1 ent vm (by omega) seld
    (dk.trans dd) um (scheduledWords words sch) (o.guards.trans um.guards)
    (ReloadEvent.priorBlock path) (ReloadEvent.tables path)
  exact finish (K := KU) entry call pre (vm.map fun _ _ _ _ edge h =>
    plain i hw edge h) ready roles keep (fun ne h => contextKept ne h) (fun ne h => pageU ne h)

theorem mmapReturnedPeer (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (body : ∀ {k a u}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      ∃ m v, v ≠ KernelObjects.Dispatch.kBlock ∧ PRRun i m u (Unmap.Returned i u v)) :
    VmImage.Plan w e sig b j i := by
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  exact returnedPeer (cost := 185) (by decide) entry call nr0 nr
    (fun o => Phys.Framed.mmapRouted o nr) (fun f hd => handlerWords19 f hd) body

theorem misalignedPeer :
    Row (fun r _ s k => r = 19 ∧ MmapMisaligned s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedPeer entry call ok.1 fun ent r => ⟨_,_,einvalFree,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapMisaligned hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2)⟩

theorem outsidePeer :
    Row (fun r _ s k => r = 19 ∧ MmapOutside s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedPeer entry call ok.1 fun ent r => ⟨_,_,enomem_ne,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapOutside hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2)⟩

theorem tooLongPeer :
    Row (fun r _ s k => r = 19 ∧ MmapTooLong s k) := by
  intro w e sig b j i n ip entry call ok
  exact mmapReturnedPeer entry call ok.1 fun ent r => ⟨_,_,enomem_ne,pearlyJ r (entryFixed ent ok.2.1)
    fun hm => Registry.PC.PhysicalJournal.Checked.Vm.mmapTooLong hm
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2.1)
      (by rw [r.first,r.second,(entryArgs ent).1,(entryArgs ent).2.1]; exact ok.2.2.2.2)⟩

theorem hugeReturnedPeer {v : Addr} {cost : Nat} (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (h : MmapHighFixed (traceWith e sig b) j)
    (br : ∀ {k a} {u y : View}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      HugeBack u (bump (hugeBytes i)) y → Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v))
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    VmImage.Plan w e sig b j i := by
  refine mmapReturnedPeer entry call nr0 fun {k a u} ent r => ?_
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

theorem hugeMisalignedPeer :
    Row (fun r _ s k => r = 19 ∧ HugeMisaligned s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedPeer entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeMisaligned hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2)) einvalFree

theorem hugeAbovePeer :
    Row (fun r i s k => r = 19 ∧ HugeAbove i s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedPeer entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeAbove hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2)) enomem_ne

theorem hugeTooLongPeer :
    Row (fun r i s k => r = 19 ∧ HugeTooLong i s k) := by
  intro w e sig b j i n ip entry call ok
  exact hugeReturnedPeer entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeTooLong hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.1)
      (by rw [r.first,(entryArgs ent).1]; exact ok.2.2.2.1)
      (by rw [r.first,r.second,(entryArgs ent).1,(entryArgs ent).2.1]; exact ok.2.2.2.2)) enomem_ne

theorem freeHugeReturnedPeer {v : Addr} {cost : Nat} (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (h : MmapFreeBig (traceWith e sig b) j)
    (br : ∀ {k a} {u y : View}, AtDispatchEntry w e sig b j i ip k a → Started i 19 (view a) u →
      HugeBack u (bump (hugeBytes i)) y → Registry.PC.PhysicalJournal.Cert cost y (MmapExit u v))
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    VmImage.Plan w e sig b j i := by
  refine mmapReturnedPeer entry call nr0 fun {k a u} ent r => ?_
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

theorem hugeShortPeer :
    Row (fun r i s k => r = 19 ∧ HugeShort i s k) := by
  intro w e sig b j i n ip entry call ok
  exact freeHugeReturnedPeer entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeShort hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.second,(entryArgs ent).2.1]; exact ok.2.2)) enomem_ne

theorem hugeEmptyPeer :
    Row (fun r i s k => r = 19 ∧ HugeEmpty i s k) := by
  intro w e sig b j i n ip entry call ok
  exact freeHugeReturnedPeer entry call ok.1 ok.2.1 (fun ent r hb =>
    Registry.PC.PhysicalJournal.Checked.Vm.hugeEmpty hb
      (by rw [(r.extra rfl).1,(entryArgs ent).2.2]; exact ok.2.1.2.2.1)
      (by rw [r.second,(entryArgs ent).2.1]; exact ok.2.2.1) ok.2.2.2) enomem_ne

theorem allocated (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr0 : (regRax (traceWith e sig b j).cpu).toNat = 19)
    (gr : MmapFixedFits (traceWith e sig b) j ∨ MmapHugeFits i (traceWith e sig b) j ∨
      MmapFreeFits i (traceWith e sig b) j ∨ MmapPageFree (traceWith e sig b) j) :
    VmImage.Plan w e sig b j i := by
  have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  have hb := entry.here.boot
  have hw : valid w := hb.1
  have src := entry.src
  have seen := src.user.cpu.ready.slot.user.cpl
  have chk := (entry.log.user seen).1
  obtain ⟨_,head⟩ := RunGuardCold.Fresh.VisitRead.vmEntryPlan entry call (cost := 185) (fun o =>
    (Phys.Framed.mmapRouted o nr).weaken fun u ⟨y,f,hd⟩ => ⟨y,f,by rw [nr]; exact hd⟩)
  refine head.plan.bind ?_
  rintro l c ⟨mem,k,a,pre,ent,hist,lo,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
  have hd19 : SysTransition.Handler y 19 0x200cae x := by
    rw [nr] at hd
    exact hd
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
  have alloc : ∃ m, Resume.PlanCost e sig (PMmapTick w e sig b i) m l c
      (FreeDoneP w e sig b i x l c) := by
    obtain ⟨di,si,fl⟩ := entryArgs ent
    rcases gr with gr | gr | gr | gr
    · obtain ⟨⟨h1,h2,h3,h4⟩,al,ins,fits,ix,st,va,fin,lt,hs⟩ := gr
      have ff : FixedFits (view a) ix st :=
        ⟨by rw [si]; exact h1,by rw [fl]; exact h2,by rw [fl]; exact h3,by rw [di]; exact h4,
          by rw [di]; exact al,by rw [di]; exact ins,by rw [di,si]; exact fits,by rw [di]; exact va,
          by rw [di,si]; exact fin,lt,hs⟩
      obtain ⟨m,body⟩ := psmallBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
        ent.selected.image (arenaOf src ent.frame) dmaC mem ff
      refine ⟨m,body.weaken ?_⟩
      rintro t d ⟨path,sel,kept,data,dma,z,posted,matchZ⟩
      exact ⟨path,sel,kept,data,dma,z,_,posted,matchZ⟩
    · obtain ⟨hh,al,gt,fits,ix,st,va,fin,lt,hs⟩ := gr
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
      refine ⟨m,body.weaken ?_⟩
      rintro t d ⟨path,sel,kept,data,dma,z,posted,matchZ⟩
      exact ⟨path,sel,kept,data,dma,z,_,posted,matchZ⟩
    · obtain ⟨hh,fit,room⟩ := gr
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
      exact pfreeBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
        ent.selected.image (arenaOf src ent.frame) dmaC mem hf hentry
    · obtain ⟨h1,h2,h3,h4⟩ := gr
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
      exact ppageBody (model := b) (k := l) (sig := sig) call.env hw sel r mt
        ent.selected.image (arenaOf src ent.frame) dmaC mem hf hentry
  obtain ⟨_,body⟩ := alloc
  apply (body.plan.map (Q := VmImage.Tick) fun _ _ _ _ edge h =>
    (mmap (model := b) (i := i) hw edge (.inr h)).tick).weaken
  rintro l' d ⟨bspan,seld,_,dd,dmad,z,v,posted,mz⟩
  have elapsed : l ≤ l' := SlotModel.FaultDispatch.RolesCut.span_le bspan
  have vm : Span e sig (PMmapAll w e sig b i) k a l' d :=
    (hist.map fun _ _ _ _ _ h => .inl h).trans (bspan.map fun _ _ _ _ _ h => .inr h)
  obtain ⟨ans,roles,_,keep,_,_⟩ := pmmapReadyX (fun edge h => PMmapAll.edge hw edge h)
    (fun h => PMmapAll.checked h) entry.here src chk call pre lo1 ent vm (by omega) seld
    (dk.trans dd) dmad r words posted mz bb
  obtain ⟨_,ready⟩ := ans
  exact finish (K := KB) entry call pre (vm.map fun _ _ _ _ edge h =>
    mmap hw edge h) ready roles keep (fun ne h => contextB ne h) (fun ne h => pageB ne h)

theorem munmapPeer : Row (fun r _ _ _ => r = 20) := by
  intro w e sig b j i n ip entry call nr0
  have nr : regRax (traceWith e sig b j).cpu = 20 := BitVec.eq_of_toNat_eq (by rw [nr0]; rfl)
  exact returnedPeer (cost := 183) (by decide) entry call nr0 nr
    (fun o => Phys.Framed.munmapRouted o nr) (fun f hd => handlerWords f hd)
    fun ent r => ⟨_,_,munmap_nonblocking _ _ _,pmunmapRunJ r.pc r.proc r.sp r.ret
      (r.arena (arenaOf entry.src ent.frame))⟩

theorem memory : VmImage.Rows (fun n => 18 ≤ n ∧ n ≤ 20) := by
  intro w e sig b j i n ip entry call range
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨ (regRax (traceWith e sig b j).cpu).toNat = 20 := by
    change 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
      (regRax (traceWith e sig b j).cpu).toNat ≤ 20 at range
    omega
  rcases three with ok | ok | ok
  · exact brkPeer entry call ok
  · rcases mmapCover i (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      obtain ⟨cost,sz,plan⟩ := SysTransition.History.framedPidAnswer call
        fun ent => SysTransition.History.framedAnswerPlan ent call.env
          (Phys.Framed.mmapRejectedAnswer ent.origin nr h)
      exact VmImage.framed entry call (by unfold mmapRejectCost at sz; omega) plan
    · exact misalignedPeer entry call ⟨ok,h⟩
    · exact outsidePeer entry call ⟨ok,h⟩
    · exact tooLongPeer entry call ⟨ok,h⟩
    · exact allocated entry call ok (.inl h)
    · exact hugeMisalignedPeer entry call ⟨ok,h⟩
    · exact hugeAbovePeer entry call ⟨ok,h⟩
    · exact hugeTooLongPeer entry call ⟨ok,h⟩
    · exact allocated entry call ok (.inr (.inl h))
    · exact hugeShortPeer entry call ⟨ok,h⟩
    · exact hugeEmptyPeer entry call ⟨ok,h⟩
    · exact allocated entry call ok (.inr (.inr (.inl h)))
    · exact allocated entry call ok (.inr (.inr (.inr h)))
  exact munmapPeer entry call ok

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.Peer
