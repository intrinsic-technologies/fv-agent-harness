import Harness.Proofs.ServiceHistoryQuoteCompare

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {stop pc : Nat} {p : Word} {pat raw : Bytes} {r : Option Bytes} {ch : UInt8}

open _root_.JobChannel.Harness

variable [StackModel σ] [Separate σ]

theorem iteration (h : Run s t 0x2fa0 stop i (ch :: raw) xs) :
    Outcome s stop i (ch :: raw) (eat xs (escapeByte ch)) := by
  have addr : gpr t 14 + (gpr t 15 <<< (0 : Nat)) + 0 = bump (gpr s 6) i := by
    rw [h.regs.base,h.regs.index,BitVec.shiftLeft_zero,wordZero]; rfl
  have src := h.saved.live.source h.source.data h.source.range
  obtain ⟨a,pa,ga⟩ := at2fa0 h.toSite.start
    (by rw [addr,← bump_zero (bump (gpr s 6) i)]; exact src.read 0 (by simp))
  rw [addr,← bump_zero (bump (gpr s 6) i),resident8 src.data 0 (by simp)] at ga
  have val : gpr a 0 = ch.toBitVec.setWidth 64 := by rw [ga]; rfl
  have ha := h.write pa ga
  have ptr : gpr a 5 + 0xffffffffffffffd7 = slot s 7 := frameOffset ha.regs 7
  obtain ⟨b,w⟩ := at2fa5 ha.toSite
    (by rw [ptr]; exact ha.saved.live.write (ha.writable 7 1 (by decide)))
  obtain ⟨hb,_⟩ := ha.put w ptr (by decide)
  have localByte : Resident b.external (slot s 7) [ch] := by
    rw [← ptr]; apply oneByte w
    rw [octet,val,Controller.octet_wide]
  obtain ⟨c,pc,gc,fc⟩ := at2fa8 hb.toSite.start
  obtain ⟨u,pu,gu⟩ := at2fac pc
  have nat : (gpr b 0).toNat = ch.toNat := by
    rw [w.regs,val,Controller.UTF8.byteWord,Controller.natWord (by have := ch.toNat_lt; omega)]
  rw [fc,nat] at pu
  have next := hb.same pu (gu.trans gc)
  have value : gpr u 0 = ch.toBitVec.setWidth 64 := by rw [gu,gc,w.regs,val]
  by_cases small : ch.toNat < 32
  · rw [decide_eq_true (by omega)] at next
    exact controlByte next ch value small
  · rw [decide_eq_false (by omega)] at next
    exact printable next ch value small (pu.mem.symm ▸ localByte)

omit [Separate σ] [StackModel σ] in
theorem increment (h : Run s t 0x3011 stop i (ch :: raw) xs) :
    ∃ u, Run s u (if raw = [] then 0x3019 else 0x2fa0) stop (i+1) raw xs := by
  obtain ⟨a,pa,ga⟩ := at3011 h.toSite.start
  obtain ⟨b,pb,gb,fb⟩ := at3014 pa
  obtain ⟨u,pu,gu⟩ := at3017 pb
  have count : gpr a 12 = word (i+1+raw.length) := by
    rw [show i+1+raw.length = i + (ch::raw).length by simp only [List.length_cons]; omega,ga]
    exact h.regs.total
  have idx : gpr a 15 = word (i+1) := by
    rw [ga,h.regs.index]
    change word i + 1 = word (i+1)
    unfold Controller.word; rw [BitVec.ofNat_add]; rfl
  rw [fb,count,idx] at pu
  have ok : Active code s u (if raw = [] then 0x3019 else 0x2fa0) := by
    have hc := h.toActive.move pu (by rw [gu,gb,ga]; rfl)
    by_cases empty : raw = []
    · subst raw; rw [List.length_nil,Nat.add_zero,beq_self_eq_true] at hc; exact hc
    have small := h.src.next.small
    have ne : word (i+1+raw.length) ≠ word (i+1) := by
      rw [Ne,← BitVec.toNat_inj,Controller.natWord (by omega),Controller.natWord (by omega)]
      have := List.length_pos_iff.mpr empty
      omega
    rw [beq_eq_false_iff_ne.mpr ne] at hc
    rw [ite_eq_right empty]; exact hc
  refine ⟨u,ok,⟨?_,?_,?_,?_,?_,?_⟩,h.src.next,pu.mem.symm ▸ h.rem⟩
  · rw [gu,gb,ga]; exact h.regs.cur
  · rw [gu,gb,ga]; exact h.regs.frame
  · rw [gu,gb,count]
  · rw [gu,gb,ga]; exact h.regs.table
  · rw [gu,gb,ga]; exact h.regs.base
  · rw [gu,gb,idx]

theorem loop (h : Run s t (if raw = [] then 0x3019 else 0x2fa0) stop i raw xs) :
    Result s stop (eat xs (escape raw ++ [34])) := by
  induction raw generalizing t i xs with
  | nil => exact close h.toActive h.regs.cur h.rem
  | cons ch raw ih =>
    rw [ite_eq_right (by simp)] at h
    obtain step := iteration h
    have e : escape (ch :: raw) = escapeByte ch ++ escape raw := rfl
    rw [e,List.append_assoc,eatAppend]
    cases eq : eat xs (escapeByte ch) <;> rw [eq] at step
    · exact step
    · obtain ⟨u,hu⟩ := step
      obtain ⟨v,hv⟩ := increment hu
      exact ih hv

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
