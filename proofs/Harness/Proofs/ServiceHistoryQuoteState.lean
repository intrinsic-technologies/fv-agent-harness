import Harness.Proofs.ServiceHistoryParseResult
import Harness.Proofs.ServiceHistoryQuoteSites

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

def slot (s : X86.State σ) (n : Nat) : Word := bump (slotSP s 7) n

structure Regs (s t : X86.State σ) (i : Nat) (raw : Bytes) : Prop where
  cur : gpr t 3 = gpr s 7
  frame : gpr t 5 = slotSP s 1
  total : gpr t 12 = word (i + raw.length)
  table : gpr t 13 = pcAt 0x291d0
  base : gpr t 14 = gpr s 6
  index : gpr t 15 = word i

structure Source (s : X86.State σ) (i : Nat) (raw : Bytes) : Prop where
  small : i + raw.length < 2^32
  below : (gpr s 6).toNat + (i + raw.length) ≤ 0x1008a7744
  data : Buffer s.external (bump (gpr s 6) i) raw

structure Run (s t : X86.State σ) (pc stop i : Nat) (raw xs : Bytes) : Prop
    extends Active code s t pc where
  regs : Regs s t i raw
  src : Source s i raw
  rem : Remaining t.external (gpr s 7) stop xs

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Regs.keep (h : Regs s t i raw) (f : ∀ j ∈ preserved, gpr u j = gpr t j) :
    Regs s u i raw :=
  ⟨(f 3 (by decide)).trans h.cur,(f 5 (by decide)).trans h.frame,
    (f 12 (by decide)).trans h.total,(f 13 (by decide)).trans h.table,
    (f 14 (by decide)).trans h.base,(f 15 (by decide)).trans h.index⟩

theorem Source.next (h : Source s i (ch :: raw)) : Source s (i+1) raw := by
  have bound := h.below
  have small := h.small
  rw [List.length_cons] at bound small
  refine ⟨by omega,by omega,?_⟩
  rw [bump_add]
  exact h.data.tail (xs := [ch]) (ys := raw)

theorem frameOffset (h : Regs s t i raw) (j : Nat) :
    gpr t 5 + (0xffffffffffffffd0 + BitVec.ofNat 64 j) = slot s j := by
  rw [h.frame]
  simp only [slot,bump,slotSP,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [show (0xffffffffffffffd0 : Word) = -8 + -8 + -8 + -8 + -8 + -8 by decide]
  simp only [BitVec.add_assoc]

end

theorem Run.pos (h : Run s t pc stop i raw xs) (j : Nat) (le : j ≤ 8) :
    (slot s j).toNat = (stackPtr t).toNat + j := by
  have hi := h.space.2
  rw [h.sp]; exact addr _ j (by rw [h.space.slot _ (by decide)]; omega)

theorem Run.writable (h : Run s t pc stop i raw xs) (j n : Nat) (le : j+n ≤ 8) :
    Writable (slot s j) n := by
  have pos := h.pos j (by omega)
  have space := h.free
  unfold Space at space
  exact .inr (by omega)

theorem Run.source (h : Run s t pc stop i raw xs) :
    Buffer t.external (bump (gpr s 6) i) raw := by
  have hi := h.src.below
  have loc := addr (gpr s 6) i (by omega)
  have room := h.space
  have above := h.above
  unfold Space at room
  exact h.src.data.move h.delta (by unfold Writes Below Span; intros; omega)

theorem Run.write (h : Run s t pc stop i raw xs) (q : Cursor code t u j)
    {reg : Reg} {v : Word} (e : gpr u = setReg (gpr t) reg v)
    (free : reg ∉ preserved := by decide) (ns : (4 : Reg) ≠ reg := by decide) :
    Run s u j stop i raw xs := by
  refine ⟨h.toActive.move q (by rw [e,setReg,ite_eq_right ns]),h.regs.keep ?_,
    h.src,q.mem.symm ▸ h.rem⟩
  intro r hr
  have ne : r ≠ reg := fun eq => free (eq ▸ hr)
  rw [e,setReg,ite_eq_right ne]

theorem Run.same (h : Run s t pc stop i raw xs) (q : Cursor code t u j)
    (e : gpr u = gpr t) : Run s u j stop i raw xs :=
  ⟨h.toActive.move q (by rw [e]),h.regs.keep (fun _ _ => by rw [e]),h.src,q.mem.symm ▸ h.rem⟩

theorem Run.put [Separate σ] (h : Run s t pc stop i raw xs)
    {v : BitVec n} (w : PutBlock t u j x v) (pos : x = slot s k) (le : k+n/8 ≤ 8) :
    Run s u j stop i raw xs ∧ Delta t.external u.external (Span (slot s k) (n/8)) := by
  subst x
  have loc := h.pos k (by omega)
  have ok := h.writable k (n/8) le
  have d : Delta t.external u.external (Span (slot s k) (n/8)) :=
    w.mem.symm ▸ storeDelta _ t v ok
  refine ⟨⟨h.toActive.put found w ok (by unfold Span; intros; left; omega),
    h.regs.keep (fun _ _ => by rw [w.regs]),h.src,?_⟩,d⟩
  obtain ⟨p,input,bound⟩ := h.rem
  have space := h.free
  have f := h.region
  have above := h.above
  have data := input.query
  unfold Space at space
  exact ⟨p,input.move d (by unfold Span; intros; omega) (by unfold Span; intros; omega),bound⟩

variable [StackModel σ] [Separate σ]

theorem Run.compare (h : Run s t pc stop i raw xs)
    (target : (pcAt j).toNat < memoryLimit σ)
    (invoke : DataWritable t (pushAddr t) 8 → ∃ u, Pushed t u 0x2a1a (pcAt j))
    (loc : gpr t 7 = gpr s 7)
    (data : Buffer t.external (gpr t 6) pat)
    (free : ∀ k, (gpr t 6).toNat ≤ k → k < (gpr t 6).toNat + pat.length → ¬ Below t 64 k)
    (small : pat.length < 2^32) (len : dword t 2 = word32 pat.length) :
    ∃ u, Run s u j stop i raw ((eat xs pat).getD xs) ∧ gpr u 0 = Eat.verdict (eat xs pat) ∧
      Delta t.external u.external (fun z => Below t 64 z ∨ Span (gpr s 7) 12 z) := by
  obtain ⟨p,v,end_⟩ := h.rem
  obtain ⟨u,res⟩ := h.toActive.compare found target invoke v loc data free small len
  exact ⟨u,⟨res.point,h.regs.keep res.kept,h.src,res.remaining end_ v⟩,res.value,res.change⟩

omit [Separate σ] in
theorem finish (h : Active code s t 0x3031)
    (val : gpr t 0 = Eat.verdict r) (out : ReturnedView t.external (gpr s 7) stop r) :
    Result s stop r := by
  obtain ⟨a,pa,ga⟩ := at3031 h.toSite.start
  have e := h.exit (x := Eat.verdict r) pa (by rw [ga]; rfl) (by rw [ga]; exact val)
  obtain ⟨u,back,mem⟩ := restore e
  exact h.result back mem out

omit [Separate σ] in
theorem fail (h : Active code s t 0x302f) : Result s stop none := by
  obtain ⟨u,pu,gu⟩ := at302f h.toSite.start
  exact finish (h.move pu (by rw [gu]; rfl)) (by rw [gu,BitVec.xor_self]; rfl)
    (by intro _ e; contradiction)

theorem close (h : Active code s t 0x3019) (loc : gpr t 3 = gpr s 7)
    (rem : Remaining t.external (gpr s 7) stop xs) : Result s stop (eat xs [34]) := by
  obtain ⟨p,v,bound⟩ := rem
  obtain ⟨a,pa,ga⟩ := at3019 h.toSite.start
  obtain ⟨b,pb,gb⟩ := at3020 pa
  obtain ⟨c,pc,gc⟩ := at3023 pb
  have hc := h.move pc (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,md⟩ := hc.literal found (Nat.lt_of_lt_of_le (by decide) h.wide)
    (at3028 hc.toSite) (pc.mem.symm ▸ v) (by rw [gc,gb,ga]; exact loc) stringImage.1
    (by rw [gc,gb,ga]; rfl) (by rw [dword,gc]; rfl)
  obtain ⟨u,pu,gu⟩ := at302d md.point.toSite.start
  refine finish (md.point.move pu (by rw [gu])) (by rw [gu]; exact md.value) ?_
  intro ys eq
  have next := md.remaining bound (pc.mem.symm ▸ v)
  rw [eq] at next
  exact pu.mem.symm ▸ next

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Quote
