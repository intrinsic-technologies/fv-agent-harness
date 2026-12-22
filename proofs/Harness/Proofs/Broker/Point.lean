import Harness.Proofs.Broker.Image

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
variable [DataModel σ] {i j : Nat} {root : X86.State σ}

structure Point (root s : X86.State σ) (i : Nat) : Prop extends Here s i where
  room : DataWritable s (pushAddr s) 8
  back : ∀ {p}, Matches s p → Matches root p

theorem beginAt (atStart : Here s i) (slot : DataWritable s (pushAddr s) 8) : Point s s i :=
  ⟨atStart,slot,fun h => h⟩

theorem Point.insideAt (h : Point root s i) (lo : 0xb ≤ i) (hi : i < 0xcf) :
    inside s := by
  unfold inside
  rw [h.rip]
  change 0x100000515 ≤ (0x10000050a + i % 2^64) % 2^64 ∧
    (0x10000050a + i % 2^64) % 2^64 < 0x1000005d9
  omega

theorem Point.advance (h : Point root s i) (step : stepTo s t) (ready : ReadyToStep t)
    (dest : t.RIP = pc j) (mem : t.external = s.external)
    (sp : gpr t 4 = gpr s 4) (lo : 0xb ≤ i) (hi : i < 0xcf)
    (target : 0xb ≤ j ∧ j ≤ 0xcf) : Point root t j := by
  have ptr : stackPtr t = stackPtr s := sp
  have no : called t = none := by
    apply aboveHelpers
    rw [dest]
    change 0x100000515 ≤ (0x10000050a + j % 2^64) % 2^64
    omega
  refine ⟨⟨ready,dest,h.wide,CodeIn.of_external_eq mem h.bytes⟩,?_,
    fun rest => h.back (.step (h.insideAt lo hi) step (.next mem ptr no) rest)⟩
  unfold pushAddr
  rw [ptr]
  exact h.room.of_external_eq mem

theorem single {bs : Bytes} {op : X86.State σ → Effect} (h : Point root s i) (j : Nat)
    (run : StepEffect (fun z => z.RIP = pc i) (codeRange (pc i) bs) op)
    (exactly : StepExact (fun z => z.RIP = pc i) (codeRange (pc i) bs) op)
    (bytes : (image.drop i).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pc j)
    (sp : ∀ u, (op s).Holds s u → gpr u 4 = gpr s 4)
    (lo : 0xb ≤ i := by decide) (hi : i < 0xcf := by decide)
    (target : 0xb ≤ j ∧ j ≤ 0xcf := by first | decide | split <;> decide) :
    ∃ t, Point root t j ∧ (op s).Holds s t := by
  have text := h.toHere.part bs bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready text h.rip
  have eq := (exactly s h.ready text h.rip t step).trans mem
  exact ⟨t,h.advance step r (e.rip.trans dest) eq (sp t e) lo hi target,e⟩

def setReg (f : Reg → Word) (r : Reg) (v : Word) := fun j => if j = r then v else f j

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem written {d : Reg} {v : Word} (write : gpr t d = v)
    (keep : ∀ j, j ≠ d → gpr t j = gpr s j) : gpr t = setReg (gpr s) d v := by
  funext j
  unfold setReg
  split
  · subst j; exact write
  · exact keep _ ‹_›

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem sameFlags {f g : StatusFlags} (h : (StatusFlagsOutcome.ofStatusFlags f).Allows g) :
    g = f := by
  cases f; cases g
  exact StatusFlags.mk.injEq .. |>.mpr h

end JobChannel.Broker.Linked
