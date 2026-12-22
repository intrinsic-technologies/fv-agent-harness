import Harness.Proofs.ProcessResultsRead
import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessResultsTruncate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness (chunkMax)
open Harness.Proofs.ProcessResults (RegularRead)
open ToolsEffects (body1d87)
open Controller (word natWord)

variable {r : KernelRun} {k n : Nat} {s : CPU} {e : ResultIO.Event} {xs bs : Bytes}

structure ReadResume (r : KernelRun) (e : ResultIO.Event) (s : CPU) (xs : Bytes) : Prop where
  here : At r e.resume 1 s
  maps : ProcessTools.Mappings (r.state e.resume) 1
  address : (r.state e.issue).cpu.GPR[6] = inputArray
  site : Binary.Site body1d87 s 0x1e09
  prior : PartialReply s xs
  room : ToolsShared.Room s
  total : gpr s 8 = word xs.length
  pointer : gpr s 12 = inputArray
  limit : xs.length ≤ ResultIO.readLimit

theorem chunk_count (h : ResultIO.Chunk r k e bs) :
    (r.state e.resume).cpu.GPR[0] = word bs.length ∧ bs.length ≤ chunkMax := by
  obtain ⟨len,_,o,u,_,bytes,_⟩ := h
  have count : (r.state e.resume).cpu.GPR[0].toNat ≤ chunkMax :=
    Nat.le_trans (Nat.le_of_eq bytes.2.1) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  have size : (r.state e.resume).cpu.GPR[0].toNat = bs.length := by
    rw [ResultIO.Event.code,BitVec.toInt_eq_toNat_cond] at len
    have bound := (r.state e.resume).cpu.GPR[0].isLt
    split at len <;> omega
  exact ⟨BitVec.eq_of_toNat_eq (by rw [natWord (by unfold chunkMax at count; omega),size]),
    size ▸ count⟩

theorem ReadResume.chunk (h : ReadResume r e s xs)
    (data : ResultIO.Chunk r k e bs) (pos : 0 < bs.length) : ReadChunk s xs bs := by
  obtain ⟨count,small⟩ := chunk_count data
  have addr : inputArray.toNat = 0x100040350 := rfl
  have area : Area inputArray bs.length := by
    unfold chunkMax at small
    exact Or.inl ⟨by omega,by omega⟩
  have physical := data.2.1
  rw [ResultIO.Event.buf,h.address] at physical
  rw [h.here.regs] at count
  exact ⟨h.site,h.room,h.prior,h.total,h.pointer,count,
    (ProcessTools.buffer_iff h.here h.maps area).mpr physical,pos,small,h.limit⟩

theorem ReadResume.positive (h : ReadResume r e s xs)
    (read : RegularRead r k n e) (physical : ToolIO.PhysicalReads r k n)
    (origins : ToolIO.ReadOrigins r k n) (ok : 0 < e.code r) :
    ∃ bs u, ResultIO.Chunk r k e bs ∧ ReadChunk s xs bs ∧ ChunkStored s u xs bs := by
  obtain ⟨bs,chunk⟩ := read.chunk physical origins (by omega)
  have len := chunk.1
  have input := h.chunk chunk (by omega)
  obtain ⟨u,out⟩ := input.put
  exact ⟨bs,u,chunk,input,out⟩

end JobChannel.HTTPS.Agent.ProcessResults
