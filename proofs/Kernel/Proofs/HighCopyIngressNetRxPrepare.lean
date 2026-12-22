import Kernel.Proofs.HighCopyIngressNetRxInspect
import Kernel.Proofs.HighCopyIngressNetRxConfig
import Kernel.Proofs.HighCopyStackBytes

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (NetCall rxStack)
open Direct.SlotModel.NetRun.Rx
  (CheckedRange validate Spilled spill spillFrame FilterStart filterStart SavedArgs savedInputs)
open Direct.RunService (Reading phaseHit Counters Ends)
open Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Registry.PC.Avoid (markOther)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h : Nat} {x y z : View}
  {pkt : RxCompletion} {live : List RxCompletion}

def RxCallInput (p : Addr) := Direct.Inputs p ∧ ¬ Window 0x123fec8 32 p

omit [Kernel.Proofs.NetworkConfig] in
theorem rxCallFree {p : Addr} (lo : 0x123fec8 ≤ p.toNat) :
    ¬ Widen Registry.PC.Journal.kept p := by
  rintro ((role|file)|other)
  · have := Registry.role_below role
    omega
  · have := Registry.file_bounds file
    omega
  · have := other.bounds
    omega

theorem RxInspected.validateSpill (s : RxInspected w e sig b h pkt live x d i a) :
    Registry.PC.PhysicalJournal.Cert (7+4) (view a)
      (fun t => ∃ v, CheckedRange (view a) v ∧ Spilled h v t) := by
  have packet := Direct.HighCopy.packet_at s.reading
  refine (validate (c := pkt) (x := view a) markOther s.pc s.id s.len s.off
    packet.small packet.nonempty packet.fits).bind (k := 4) ?_
  intro v valid
  have bp := (valid.keep 5 (by decide) (by decide)).trans s.bp
  have ax := (valid.keep 0 (by decide) (by decide)).trans s.rax
  have free : ∀ p, Window 0x123fed0 24 p → ¬ Widen Registry.PC.Journal.kept p := by
    intro p hp
    unfold Window at hp
    exact rxCallFree (by omega)
  exact (spill markOther free valid.pc bp ax).weaken fun _ out => ⟨v,valid,out⟩

structure RxAtFilter (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (x : View) (d : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  kernel : KernelState c
  kept : Kept d c
  data : DataKept d c
  reading : Reading e sig b h pkt live j c
  frame : Frame RxCallInput (rxStack x 0x123fed0) c.cpu.external
  call : ∃ u v, FilterStart pkt u v ∧ Matches v (view c) ∧
    SavedArgs x.regs[6] x.regs[2] u.ram ∧ u.regs[5] = 0x123ff10 ∧
    u.regs[3] = bump pkt.len ∧ u.regs[13] = 0x1605000 ∧ u.regs[14] = bump pkt.id

theorem RxInspected.prepare (s : RxInspected w e sig b h pkt live x d i a)
    (handler : KernelHandler w e sig) :
    Resume.PlanCost e sig (RxProbeTick w e sig b) ((7+4)+(1+12)) i a
      (RxAtFilter w e sig b h pkt live x d) := by
  have save := rxFollowReading handler s.ready s.kernel s.reading s.validateSpill (.refl _)
  refine (save.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ t => .inl t).bind (m := 1+12) ?_
  intro k g cut
  obtain ⟨t,⟨v,ok,wr⟩,mt⟩ := cut.result
  have same : KeepsRegs [0,8] (view a).regs (view g).regs := by
    intro q hq keep
    have a0 : q ∉ [0] := fun h => keep (by simp at h ⊢; omega)
    have a8 : q ∉ [8] := fun h => keep (by simp at h ⊢; omega)
    rw [mt.regs,wr.keep q hq a0,ok.keep q hq a8]
  have read := rxReadEnds handler cut.ready cut.kernel cut.reading (mt.pc.trans wr.pc)
    ((same 13 (by decide) (by decide)).trans s.ring) (by rw [mt.regs,wr.rax])
  refine (read.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ t => .inr t).bind (m := 12) ?_
  rintro l f ⟨word,test,out⟩
  have after : KeepsRegs [0,8] (view a).regs (view f).regs := by
    intro q hq keep
    have nz : q ≠ 0 := fun h => keep (by simp [h])
    simp only [out.regsEq,Vector.getElem_set,Ne.symm nz,↓reduceIte]
    exact same q hq keep
  have status : (~~~((view f).regs[0].setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends pkt := by
    rw [out.regsEq,Vector.getElem_set_self]
    exact test
  have id := (after 14 (by decide) (by decide)).trans s.id
  have len := (after 3 (by decide) (by decide)).trans s.len
  have cert := filterStart (x := view f) (c := pkt) (P := Widen Registry.PC.Journal.kept)
    markOther (fun _ hp => rxCallFree hp.1) out.ip
    ((after 4 (by decide) (by decide)).trans s.sp) status id len
    ((after 1 (by decide) (by decide)).trans s.off) (Direct.HighCopy.packet_at out.reading).small
  have path := rxFollowReading handler out.ready out.kernel out.reading cert (.refl _)
  refine (path.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ t => .inl t).weaken ?_
  intro j c last
  obtain ⟨z,start,matchZ⟩ := last.result
  have mid : Frame Direct.Inputs t.ram (view f).ram :=
    mt.mem.trans (out.frame.mono fun _ hp => Direct.Inputs.stable s.ready.world hp)
  have args := SavedArgs.spill wr ((ok.keep 7 (by decide) (by decide)).trans s.proc)
  rw [ok.keep 6 (by decide) (by decide),s.dest,ok.keep 2 (by decide) (by decide),s.cap] at args
  refine ⟨last.ready,last.kernel,((s.kept.trans cut.kept).trans out.kept).trans last.kept,
    ((s.data.trans cut.data).trans out.data).trans last.data,last.reading,?_,view f,z,start,matchZ,
    args.frame (mid.mono savedInputs),(after 5 (by decide) (by decide)).trans s.bp,len,
    (after 13 (by decide) (by decide)).trans s.ring,id⟩
  have stack : Frame RxCallInput a.cpu.external t.ram := by
    rw [wr.ram]
    change Frame RxCallInput (view a).ram _
    rw [← ok.mem]
    refine (spillFrame v).mono ?_
    rintro p ⟨_,outside⟩
    unfold Window at outside ⊢
    omega
  refine ((((s.frame.mono (Q := RxCallInput) fun _ hp => hp.1).trans stack).trans
    (mid.mono fun _ hp => hp.1)).trans (start.frame.mono ?_)).trans
    (matchZ.mem.mono fun _ hp => hp.1)
  rintro p ⟨_,outside⟩
  unfold Window at outside ⊢
  omega

theorem RxProbe.reachFilter (probe : RxProbe w e sig b h x i a j d)
    (handler : KernelHandler w e sig) (net : NetCall x) (counts : Counters x.ram h)
    (hit : phaseHit h ((view d).regs[1].setWidth 32)) :
    ∃ pkt live, Resume.PlanCost e sig (RxProbeTick w e sig b) 38 j d
      (RxAtFilter w e sig b h pkt live x d) := by
  obtain ⟨pkt,live,inspect⟩ := probe.inspect handler net counts hit
  exact ⟨pkt,live,inspect.bind (m := 24) fun result => result.prepare handler⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
