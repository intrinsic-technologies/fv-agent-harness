import Kernel.Proofs.HighCopyIngressNetRxProbeTyped
import Kernel.Proofs.HighCopyIngressNetRxFetch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.DwordCompare (NetCall RxReady rxStack)
open Direct.SlotModel.NetRun.Rx (ToPoll index)
open Direct.RunService (Reading phaseHit Counters)
open Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.NetRun.Rx (branch toFields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h : Nat} {x y z : View}
  {pkt : RxCompletion} {live : List RxCompletion}

structure RxIndexed (h : Nat) (x t : View) : Prop where
  pc : t.pc = 0x209744
  rax : t.regs[0] = (BitVec.ofNat 8 h).setWidth 64
  rcx : t.regs[1] = index h
  r13 : t.regs[13] = 0x1605000
  sp : t.regs[4] = 0x123fed0
  bp : t.regs[5] = 0x123ff10
  proc : t.regs[7] = Transport.proc Direct.ProcessRun.lm 0
  dest : t.regs[6] = x.regs[6]
  cap : t.regs[2] = x.regs[2]
  ram : t.ram = rxStack x 0x123fed0

omit [Kernel.Proofs.NetworkConfig] in
theorem rxHitIndex (net : NetCall x) (counts : Counters x.ram h)
    (start : RxReady x y) (pre : ToPoll h y z)
    (hit : phaseHit h ((view d).regs[1].setWidth 32)) :
    Registry.PC.PhysicalJournal.Cert (7+4) (polledView z d) (RxIndexed h x) := by
  have eax : (polledView z d).regs[0].setWidth 32 = RunService.counter h := by
    simp [polledView,pre.eax]
  have word : (polledView z d).regs[1].setWidth 32 = (view d).regs[1].setWidth 32 := by
    simp [polledView]
  refine (branch rfl eax word).bind (m := 4) ?_
  intro u br
  have ram : u.ram = y.ram := br.mem.trans pre.mem
  have low : memLoad u.ram 0x62a9e8 8 = BitVec.ofNat 8 h := by
    rw [ram,start.frame.load (n := 8) (a := 0x62a9e8) (by simp [Inside,Window]; omega)]
    exact counts.headByte
  apply (toFields (br.hit hit) low).weaken
  intro t out
  refine ⟨out.pc,out.rax,out.rcx,out.r13,?_,?_,?_,?_,?_,out.mem.trans (ram.trans start.ram)⟩
  · rw [out.keep 4 (by decide) (by decide),br.keep 4 (by decide) (by decide)]
    simp [polledView,pre.keep 4 (by decide) (by decide),start.sp]
  · rw [out.keep 5 (by decide) (by decide),br.keep 5 (by decide) (by decide)]
    simp [polledView,pre.keep 5 (by decide) (by decide),start.bp]
  · rw [out.keep 7 (by decide) (by decide),br.keep 7 (by decide) (by decide)]
    simp [polledView,pre.keep 7 (by decide) (by decide),start.keep 7 (by decide) (by decide)]
    exact net.proc
  · rw [out.keep 6 (by decide) (by decide),br.keep 6 (by decide) (by decide)]
    simp [polledView,pre.keep 6 (by decide) (by decide),start.keep 6 (by decide) (by decide)]
  · rw [out.keep 2 (by decide) (by decide),br.keep 2 (by decide) (by decide)]
    simp [polledView,pre.keep 2 (by decide) (by decide),start.keep 2 (by decide) (by decide)]

structure RxInspected (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion)
    (x : View) (d : PlatformState) (l : Nat) (f : PlatformState) : Prop where
  ready : HighCert.Ready w e f
  kernel : KernelState f
  kept : Kept d f
  data : DataKept d f
  reading : Reading e sig b h pkt live l f
  frame : Frame Direct.Inputs (rxStack x 0x123fed0) f.cpu.external
  pc : f.cpu.RIP = 0x209756
  rax : (view f).regs[0] = (BitVec.ofNat 8 h).setWidth 64
  id : (view f).regs[14] = bump pkt.id
  len : (view f).regs[3] = bump pkt.len
  off : (view f).regs[1] = bump pkt.metadata.offset.toNat
  ring : (view f).regs[13] = 0x1605000
  sp : (view f).regs[4] = 0x123fed0
  bp : (view f).regs[5] = 0x123ff10
  proc : (view f).regs[7] = Transport.proc Direct.ProcessRun.lm 0
  dest : (view f).regs[6] = x.regs[6]
  cap : (view f).regs[2] = x.regs[2]

theorem RxProbe.inspect (probe : RxProbe w e sig b h x i a j d)
    (handler : KernelHandler w e sig) (net : NetCall x) (counts : Counters x.ram h)
    (hit : phaseHit h ((view d).regs[1].setWidth 32)) :
    ∃ pkt live, Resume.PlanCost e sig (RxProbeTick w e sig b) ((7+4)+3) j d
      (RxInspected w e sig b h pkt live x d) := by
  obtain ⟨_,_,_,_,_,start,pre,mz,active,_,read⟩ := probe.route
  obtain ⟨pkt,live,head⟩ := read.acquire active hit
  have cert := rxHitIndex net counts start pre hit
  have path := rxFollowReading handler read.ready read.kernel head cert (read.viewMatch mz)
  refine ⟨pkt,live,(path.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ s => .inl s).bind
    (m := 3) ?_⟩
  intro k c cut
  obtain ⟨t,idx,mt⟩ := cut.result
  have fields := rxFields handler cut.ready cut.kernel cut.reading (mt.pc.trans idx.pc)
    (by rw [mt.regs,idx.r13]) (by rw [mt.regs,idx.rcx])
  refine (fields.map (Q := RxProbeTick w e sig b) fun _ _ _ _ _ s => .inr s).weaken ?_
  intro l f out
  have fr : Frame Direct.Inputs (rxStack x 0x123fed0) c.cpu.external := by
    rw [← idx.ram]
    exact mt.mem
  refine ⟨out.ready,out.kernel,cut.kept.trans out.kept,cut.data.trans out.data,out.reading,
    fr.trans (out.frame.mono fun _ hp => Direct.Inputs.stable cut.ready.world hp),out.ip,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [out.regsEq,mt.regs]
  · simpa using idx.rax
  · simp
  · simp
  · simp
  · simpa using idx.r13
  · simpa using idx.sp
  · simpa using idx.bp
  · simpa using idx.proc
  · simpa using idx.dest
  · simpa using idx.cap

end Kernel.Proofs.Direct.SlotModel.NetRow
