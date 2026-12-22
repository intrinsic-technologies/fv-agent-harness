import Kernel.Proofs.ServiceControl
import Kernel.Proofs.ServiceReplayRx
import Kernel.Proofs.DmaRunGuards

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Service (Memory Pair)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cfg : Config} {m n : Ram} {s : Step cfg m} {t : Step cfg n}
  {d : Device} {i : Input}

private theorem pairedRead (h : Pair s t) (i : Input) :
    Pair (NicBar.readPhase s i) (NicBar.readPhase t i) := by
  simp only [NicBar.readPhase,h.nic]
  split
  · apply Service.Pair.branch
    · exact (h.ctrl _).read_request _
    · exact h
  · exact h

private theorem pairedAdmin (h : Pair s t) (i : Input) :
    Pair (NicBar.adminPhase s i) (NicBar.adminPhase t i) := by
  simp only [NicBar.adminPhase,h.nic]
  split
  · apply Service.Pair.branch
    · exact (h.ctrl _).admin i _
    · exact h
  · exact h

private theorem pairedControl (h : Pair s t) (target : ControlTargets t i) :
    ControlTargets s i := by
  have r := pairedRead h i
  have a := pairedAdmin r i
  constructor
  · unfold ReadTarget
    rw [h.nic,h.mem.reg (off := Reg.mmioResp) (len := 8) (by decide)]
    exact target.read
  · unfold AcqTarget
    rw [r.nic,r.mem.reg (off := Reg.acqBase) (len := 8) (by decide),
      r.mem.reg (off := Reg.acqCaps) (len := 4) (by decide)]
    exact target.admin
  · rcases target.event with regs | empty
    · left
      constructor
      · rw [a.mem.reg (by decide)]
        exact regs.base
      · rw [a.mem.reg (by decide)]
        exact regs.caps
    · right
      rw [a.nic]
      exact empty

private theorem pairedWire (h : Memory cfg m n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (safe : SafeAdmin d n) : SafeAdmin d m := by
  intro tail posted
  obtain ⟨count,cmd,read,ok⟩ := safe tail posted
  refine ⟨count,cmd,?_,ok⟩
  refine (h.dma ?_).trans read
  apply Service.Replay.insideDma dma
  · change 0x1600000 ≤ 0x1601000 + d.adminHead % 32 * 64
    omega
  · change 0x1601000 + d.adminHead % 32 * 64 + 64 ≤ 0x1a00000
    omega

private theorem pairedTx (h : Memory cfg m n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (reads : EgressRun.ReadsTx cfg d n) : EgressRun.ReadsTx cfg d m := by
  refine ⟨by rw [h.owedTx]; exact reads.valid,?_⟩
  intro p id f debt
  rw [h.owedTx] at debt
  obtain ⟨posted,small,size⟩ := reads.sources _ _ _ debt
  obtain ⟨desc,read,addr⟩ := posted.descriptor
  refine ⟨⟨posted.queue,desc,?_,addr⟩,small,size⟩
  refine (h.dma ?_).trans read
  apply Service.Replay.insideDma dma
  · change 0x1600000 ≤ 0x1604000 + 16 * (p % 256)
    omega
  · change 0x1604000 + 16 * (p % 256) + 16 ≤ 0x1a00000
    omega

theorem Guards.agree (h : Guards cfg d n i) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (agree : Memory cfg m n) : Guards cfg d m i := by
  have captured : Pair (captureStep cfg d m) (captureStep cfg d n) := by
    unfold captureStep
    rw [agree.events]
    exact List.foldl_rel (r := Pair) (Service.Pair.begin_pair d agree)
      (fun _ _ _ _ hs => hs.trigger _)
  have prepared : Pair (prepareService cfg d m i (barEvents cfg m))
      (prepareService cfg d n i (barEvents cfg n)) := by
    rw [agree.events]
    exact Service.preparation d i _ agree
  have pending : RxCqTarget (serviceControl (captureStep cfg d m) i).nic := by
    rw [(captured.control i).nic]
    exact h.prepare.rx
  refine ⟨⟨pairedControl captured h.prepare.control,pending⟩,?_,⟨?_,?_,pending,?_,?_⟩,?_⟩
  · rw [prepared.nic]
    exact h.tx
  · rw [agree.events]
    exact h.inputs.sq
  · intro a tail ready
    dsimp only [a] at tail ⊢
    rw [captured.nic] at tail
    unfold RunIngress.AqLayout
    rw [captured.mem.reg (off := Reg.aqBase) (len := 8) (by decide),
      captured.mem.reg (off := Reg.aqCaps) (len := 4) (by decide)]
    exact h.inputs.aq tail ready
  · intro a ready
    dsimp only [a]
    rw [prepared.nic]
    exact pairedTx prepared.mem dma (h.inputs.tx ready)
  · rw [(Service.operation d i agree).nic]
    exact h.inputs.targets
  · intro a ready
    dsimp only [a]
    rw [captured.nic]
    exact pairedWire captured.mem dma (h.admin ready)

end Kernel.Proofs.Direct.DmaRun
