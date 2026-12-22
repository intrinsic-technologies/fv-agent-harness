import Harness.Proofs.ServiceDecodeDocCursor
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc

def spaceAt (b : UInt8) : Word := pcAt (0x291f0 + b.toNat)

omit [Bindings] in
theorem spacePin (b : UInt8) :
    RoSlice (0x291f0 + b.toNat) [if whitespace b then 1 else 0] := by
  exact (show ∀ c : UInt8,
    RoSlice (0x291f0 + c.toNat) [if whitespace c then 1 else 0] by decide +kernel) b

omit [Bindings] in
theorem spaceAddr (b : UInt8) :
    (b.toBitVec.setWidth 32).setWidth 64 + (0x1000291f0#64 <<< (0 : Nat)) + 0 =
      spaceAt b := by
  exact (show ∀ c : UInt8,
    (c.toBitVec.setWidth 32).setWidth 64 + (0x1000291f0#64 <<< (0 : Nat)) + 0 =
      spaceAt c by decide) b

theorem spaceRd (ro : Constants t.external) (b : UInt8) :
    DataReadable t (spaceAt b) 1 := by
  have := b.toNat_lt
  unfold spaceAt
  have := constantAddr (i := 0x291f0 + b.toNat) (by omega)
  exact ro.readable t rfl _ _ (by omega) (by omega)

theorem spaceTest (ro : Constants m) (b : UInt8) :
    (memLoad m (spaceAt b) 8 == (0 : BitVec 8)) = !whitespace b := by
  have rd := resident8 (ro.data (spacePin b)) 0 (by simp)
  rw [bump_zero,List.getElem_cons_zero] at rd
  rw [spaceAt,rd]
  cases whitespace b <;> rfl

def Stable (t u : X86.State σ) (a b : Reg) : Prop :=
  ∀ r, r ≠ 0 → r ≠ a → r ≠ b → gpr u r = gpr t r

structure Skipped (s t u : X86.State σ) (pc j : Nat) (xs : Bytes) (a b : Reg) : Prop
    extends Track s u t.external pc (Moved s) where
  cursor : Scan s u (skip j xs) (ws xs)
  stable : Stable t u a b

theorem Skipped.skipOne {e : Reg} (p : Skipped s u v pc (j+1) xs a e)
    (d : Changed t.external u.external (Moved s)) (same : Stable t u a e)
    (space : whitespace b = true) : Skipped s t v pc j (b::xs) a e := by
  obtain ⟨k,w⟩ := skip_cons (j := j) (xs := xs) space
  exact ⟨⟨p.toInReply,d.trans p.diff⟩,by rw [k,w]; exact p.cursor,
    fun r hr ha he => (p.stable r hr ha he).trans (same r hr ha he)⟩

variable [Separate σ]

theorem consume (p : InReply s t pc 0) (r : Scan s t j (b::xs))
    (q : Cursor c t u i) (inc : gpr u 0 = gpr t 0 + 1)
    (keep : ∀ x, x ≠ 0 → gpr u x = gpr t x)
    (w : PutBlock u v k (gpr u 5 + (-88#64)) (gpr u 0)) :
    Track s v t.external k (Moved s) ∧ Scan s v (j+1) xs ∧
    ∀ x, x ≠ 0 → gpr v x = gpr t x := by
  have pu := (Track.init p (Moved s)).later q (keep 5 (by decide))
    (keep 4 (by decide)) (keep 3 (by decide))
  obtain ⟨pv,ptr⟩ := pu.save w (pu.address 88) (by decide) (by decide) (fun _ h => h)
  exact ⟨pv,r.next p.args pv.diff (by rw [w.regs]; exact inc)
    (by rw [w.regs]; exact keep 9 (by decide)) (by rw [w.regs]; exact ptr),
    fun x ne => by rw [w.regs]; exact keep x ne⟩

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
