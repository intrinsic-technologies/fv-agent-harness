import Harness.Proofs.ProcessScrubEvidence
import Harness.Proofs.ServiceStepsLoads

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessScrub
open Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.Broker.Linked
open X86.Machine (PhysicalMemory)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {root s u : Slot.CPU} {ra : Word} {lo hi : Nat} {page file : ByteArray}

private theorem range {x : Word} {i n : Nat} (lt : i < n)
    (low : 0x100060130 ≤ x.toNat) (high : x.toNat+n ≤ 0x100166691) :
    0x100060130 ≤ (bump x i).toNat ∧ (bump x i).toNat < 0x100166691 := by
  have addr : (bump x i).toNat = x.toNat + i := History.Machine.addr x i (by omega)
  omega

private theorem first {x : Word} {n : Nat} (h : Slot.Loads s.external.ram)
    (low : 0x100060130 ≤ x.toNat) (high : x.toNat+n ≤ 0x100166691) (i : Nat) (lt : i < n) :
    PhysicalMemory.read s.external (bump x i) = some 0 := by
  have inside := range lt low high
  have area : Slot.Area (bump x i) 1 := .inl (by omega)
  exact (Slot.atPhys _ area).trans (h.zero _ (by omega) (by omega))

theorem Scratch.loads (h : Slot.Loads s.external.ram) : Scratch s := by
  refine ⟨?_,?_,first (s := s) (x := arenaAddr) (n := arenaSize) h (by decide) (by decide)⟩
  · intro i lt
    rw [List.getElem_replicate]
    rw [List.length_replicate] at lt
    exact first (s := s) (x := inBuf) (n := 16396) h (by decide) (by decide) i lt
  · intro i lt
    rw [List.getElem_replicate]
    rw [List.length_replicate] at lt
    exact first (s := s) (x := lineBuf) (n := 8193) h (by decide) (by decide) i lt

theorem Scratch.move (h : Scratch s) (ch : Binary.Change s u lo hi)
    (high : 0x100166691 ≤ lo) : Scratch u := by
  have same {x : Word} {n : Nat} (low : 0x100060130 ≤ x.toNat)
      (top : x.toNat+n ≤ 0x100166691) (i : Nat) (lt : i < n) :
      PhysicalMemory.read u.external (bump x i) = PhysicalMemory.read s.external (bump x i) :=
    ch.other _ (.inl (Nat.lt_of_lt_of_le (range lt low top).2 high))
  refine ⟨?_,?_,?_⟩
  · intro i lt
    exact (same (x := inBuf) (n := 16396) (by decide) (by decide) i
      (by simpa only [List.length_replicate] using lt)).trans (h.1 i lt)
  · intro i lt
    exact (same (x := lineBuf) (n := 8193) (by decide) (by decide) i
      (by simpa only [List.length_replicate] using lt)).trans (h.2.1 i lt)
  · intro i lt
    exact (same (x := arenaAddr) (n := arenaSize) (by decide) (by decide) i lt).trans
      (h.2.2 i lt)

theorem Scratch.launched (h : Scratch root) (main : Code.MainEntry root s ra)
    (run : Code.Launched root s u page file) : Scratch u := by
  obtain ⟨entry,invoke,result,_⟩ := run.invoked
  have lower := run.frame.high
  have distance := run.frame.dist
  rw [run.sp] at lower distance
  have bound : 0x100166691 ≤ Launch.Machine.srcEnd := by decide
  have sp := invoke.distance
  exact ((h.move main.delta (by omega)).move invoke.delta (by omega)).move
    result.delta.change (by decide)

end Harness.Proofs.ProcessScrub
