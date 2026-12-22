import Harness.Proofs.ServiceHistoryParser

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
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
variable {stop : Nat} {p : Word} {pat : Bytes} {r : Option Bytes}

def Remaining (m : σ) (cur : Word) (stop : Nat) (xs : Bytes) :=
  ∃ p : Word, View m cur p xs ∧ p.toNat + xs.length = stop

def ReturnedView (m : σ) (cur : Word) (stop : Nat) (r : Option Bytes) :=
  ∀ ys, r = some ys → Remaining m cur stop ys

structure Parsed (s t : X86.State σ) (stop : Nat) (r : Option Bytes) : Prop where
  back : Back s t (Eat.verdict r) (gpr t 2)
  delta : Delta s.external t.external (Writes s)
  view : ReturnedView t.external (gpr s 7) stop r

def Result (s : X86.State σ) (stop : Nat) (r : Option Bytes) : Prop := ∃ t, Parsed s t stop r

theorem Active.result (h : Active c s t i) (back : Back s u (Eat.verdict r) x)
    (e : u.external = t.external) (view : ReturnedView t.external (gpr s 7) stop r) :
    Result s stop r := ⟨u,back.size.symm ▸ back,e.symm ▸ h.delta,e.symm ▸ view⟩

theorem Matched.remaining (h : Matched c s t u j p xs pat (eat xs pat))
    (end_ : p.toNat + xs.length = stop) (input : View t.external (gpr s 7) p xs) :
    Remaining u.external (gpr s 7) stop ((eat xs pat).getD xs) := by
  have v := h.view
  cases e : eat xs pat <;> rw [e] at v
  · exact ⟨p,v,end_⟩
  · rename_i ys
    have split := eat_iff.mp e
    have bound := input.query
    rw [split,List.length_append] at end_ bound
    refine ⟨bump p pat.length,v,?_⟩
    change (bump p pat.length).toNat + ys.length = _
    rw [addr _ _ (by omega)]; omega

theorem Active.put [Separate σ] (h : Active c s t i) (pin : c.found image)
    {value : BitVec n} (w : PutBlock t u j x value) (ok : Writable x (n/8))
    (owner : ∀ l, Span x (n/8) l → Span (stackPtr t) 8 l ∨ Span (gpr s 7) 12 l) :
    Active c s u j := by
  have d : Delta t.external u.external (Span x (n/8)) := w.mem.symm ▸ storeDelta _ t value ok
  exact h.commit pin w.next w.ready w.rip (by rw [w.regs]) d (fun l hl => .inr (owner l hl))

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem wordZero (v : Word) : v + 0 = v := BitVec.add_zero _

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem low32 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem advanceEnd (v : View m x p (xs ++ ys)) (eq : p.toNat + (xs ++ ys).length = stop) :
    (bump p xs.length).toNat + ys.length = stop := by
  have h := v.query
  rw [List.length_append] at h eq
  rw [addr _ _ (by omega)]; omega

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
