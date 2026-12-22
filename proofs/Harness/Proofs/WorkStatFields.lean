import Harness.Proofs.ProcessToolsBuffers
import Harness.Proofs.ProcessResultsSpec
import Harness.Proofs.ProcessToolFiles

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.WorkStat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer (Resident bump)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared (Mem CPU Area At)
open Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Elf Kernel.Spec.Platform

variable {m : Mem} {a : BitVec 64} {r : KernelRun} {s : CPU} {k n : Nat}
  {path : Files.Path} {e : ResultIO.Event}

private def le (v len : Nat) := (littleEndianBytes v len).data.toList

private theorem leLength (v len : Nat) : (le v len).length = len := by
  simp [le, littleEndianBytes]

private theorem load {v w : Nat} (h : Resident m a (le v (w/8)))
    (whole : w % 8 = 0) (small : v < 2^w) :
    (memLoad m a w).toNat = v := by
  have eq : memLoad m a w = BitVec.ofNat w v := by
    apply memLoad_eq_of_memByte whole
    intro i hi
    have byte := h i (by rw [leLength]; exact hi)
    change (PhysicalMemory.read m (bump a i)).getD 0 = _
    rw [byte]
    simp only [Option.getD_some, le, littleEndianBytes, List.toList_toArray,
      List.getElem_map, List.getElem_range, storedByte, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small]
    <;> rfl
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private def record (m : Ram) (u : Files.Inode) :=
  le 1 8 ++ le (Files.generation m u).toNat 8 ++ le (Files.mode m u) 4 ++
    le (Files.owner m u) 4 ++ le (Files.size m u) 8

structure Values (m : Mem) (sp : BitVec 64) (ram : Ram) (u : Files.Inode) : Prop where
  mode : (memLoad m (sp + 0x50) 32).toNat = Files.mode ram u
  uid : (memLoad m (sp + 0x54) 32).toNat = Files.owner ram u
  size : (memLoad m (sp + 0x58) 64).toNat = Files.size ram u

private theorem values {sp : BitVec 64} {ram : Ram} {u : Files.Inode}
    (h : Resident m (sp + 0x40) (record ram u)) : Values m sp ram u := by
  unfold record at h
  have mode := h.head.head.tail
  have uid := h.head.tail
  have size := h.tail
  simp only [List.length_append, leLength, bump, BitVec.add_assoc] at mode uid size
  exact ⟨load (w := 32) mode (by decide) (UInt32.toNat_lt _),
    load (w := 32) uid (by decide) (UInt32.toNat_lt _),
    load (w := 64) size (by decide) (BitVec.isLt _)⟩

theorem file (hist : Kernel.Spec.Guarantees.ProcessView.Files.History large r.state k (k+n))
    (lo : k ≤ e.issue) (hi : e.resume ≤ k+n) (call : Call large r.state 1 e.issue)
    (next : Next r.state 1 e.issue e.resume)
    (args : ToolIO.Arguments (r.state e.issue) 1 (.stat path))
    (here : At r e.resume 1 s) (maps : ProcessTools.Mappings (r.state e.resume) 1)
    (sp : BitVec 64) (addr : e.buf r = (sp + 0x40).toNat) (area : Area (sp + 0x40) 32) :
    ResultIO.FileCall r k e (.stat path) ∧
    (0 ≤ e.code r → ∃ u, Files.AtPath (fsRam r e.issue) path u ∧
      Values s.external sp (fsRam r e.issue) u) := by
  have num := Harness.Proofs.ProcessToolFiles.arguments_number args
  obtain ⟨t,lt,applied,ret,frame⟩ := hist.returned 1 _ _ lo hi call num next
  have success (good : 0 ≤ e.code r) :
      Files.Success (r.state e.issue) (r.state t) 1 := by
    unfold ResultIO.Event.code at good
    rw [ret] at good
    exact (hist.applied 1 _ _ lo (by omega) call num applied).result.resolve_left
      (Int.not_lt.mpr good)
  refine ⟨⟨args,trivial,t,lt,applied,ret.symm,success⟩,?_⟩
  intro good
  have result := success good
  have nr : (r.state e.issue).cpu.GPR[0].toNat = 8 := args.1
  simp only [Files.Success, nr] at result
  obtain ⟨u,atPath,data⟩ := result.2 path args.2.1
  have delivered : BytesAt (r.state e.resume) 1 (e.buf r) (record (fsRam r e.issue) u) :=
    ProcessTools.preserve frame data
  rw [addr] at delivered
  refine ⟨u,atPath,values ((ProcessTools.buffer_iff (s := s)
    (a := sp + 0x40) (bs := record (fsRam r e.issue) u) here maps ?_).mpr delivered)⟩
  simpa only [record,List.length_append,leLength] using area

end JobChannel.HTTPS.Agent.WorkStat
