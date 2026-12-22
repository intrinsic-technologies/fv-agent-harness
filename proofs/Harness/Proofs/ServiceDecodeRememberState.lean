import Harness.Proofs.ServiceDecodeAdd
import Harness.Proofs.ServiceDecodeRememberOps
import Harness.Proofs.ServiceDecodeStart
import Harness.Proofs.ServiceElfStrcmp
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

abbrev identifiers : Word := 0x100de7780
def idSlot (i : Nat) := identifiers + (BitVec.ofNat 64 i <<< (2 : Nat)) + 0

structure Seen (m : σ) (seen : List Bytes) : Prop where
  bound : seen.length ≤ 137
  count : field32 m idCount seen.length
  row : ∀ i (h : i < seen.length), ∃ j, field32 m (idSlot i) j ∧ StringRow m j seen[i]

inductive MaybeString (m : σ) (i : Nat) : Option Bytes → Prop where
  | other (kind : memLoad m (cell i 0) 32 ≠ 3) : MaybeString m i none
  | string {bs : Bytes} (kind : field32 m (cell i 0) 3) (text : StringRow m i bs) :
      MaybeString m i (some bs)

def RememberWrites (i j : Nat) := SpanAt idCount 4 j ∨ (i < 137 ∧ SpanAt (idSlot i) 4 j)

structure RememberDone (s t : X86.State σ) (before after : List Bytes) (n : Nat) : Prop where
  result : Back s t t.external (BitVec.ofNat 64 n)
  delta : Changed s.external t.external (fun j => Spills s 9 j ∨ RememberWrites before.length j)
  names : Seen t.external after
  unchanged : before = after → Changed s.external t.external (Spills s 9)

omit [Bindings] in
theorem idSlot_nat (small : i ≤ 137) : (idSlot i).toNat = 0x100de7780 + i*4 := by
  have base : identifiers.toNat = 0x100de7780 := rfl
  simp only [idSlot,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
    Nat.shiftLeft_eq,base,show (0 : Word).toNat = 0 from rfl]
  omega

omit [Bindings] in
theorem idSlot_area (small : i < 137) : Area (idSlot i) 4 := by
  right; right; left; rw [idSlot_nat (by omega)]; omega

theorem Seen.transport (h : Seen m seen) (d : Changed m m' P)
    (off : ∀ k, 0x1008a7744 ≤ k → k < 0x100de79a4 → ¬ P k) :
    Seen m' seen := by
  have := h.bound
  have c : idCount.toNat = 0x1008a7744 := rfl
  refine ⟨h.bound,(d.load _ _ (by omega) (fun k a b => off k (by omega) (by omega))).trans h.count,?_⟩
  intro i hi
  obtain ⟨j,left,right⟩ := h.row i hi
  have := idSlot_nat (i := i) (by omega)
  exact ⟨j,(d.load _ _ (by omega) (fun k a b => off k (by omega) (by omega))).trans left,
    right.transport d (fun k a b => off k (by omega) (by omega))⟩

variable [Separate σ]

theorem Callee.names (p : Callee s t pc Nowhere) (h : Seen s.external seen) : Seen t.external seen := by
  have := p.args.room.1
  exact h.transport p.total (by simp only [Spills,Nowhere,or_false]; intros; omega)

theorem Callee.string (p : Callee s t pc Nowhere) (h : StringRow s.external i bs) :
    StringRow t.external i bs := by
  have := p.args.room.1
  exact h.transport p.total (by simp only [Spills,Nowhere,or_false]; intros; omega)

theorem Callee.strcmp [StackModel σ] (p : Callee s t i P) (w : Pushed t u 0xe0 (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ)
    (left : CText t.external (gpr t 7) xs) (right : CText t.external (gpr t 6) ys) :
    ∃ v, Callee s v j P ∧ Changed t.external v.external (ChildSlots s) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨low,high⟩ := p.args.room
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (ChildSlots s) :=
    (init.widen (by unfold SpanAt ChildSlots; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt ChildSlots; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strcmpFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u →
      ToolsArgs.CStringAt t' (gpr u 7) xs ∧ ToolsArgs.CStringAt t' (gpr u 6) ys := by
    intro t' mem
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    have live : Loaded t'.external := mem.symm ▸ d.live p.loaded
    have one {x : Word} {bs : Bytes} (input : CText t.external x bs) : ToolsArgs.CStringAt t' x bs := by
      have := input.lo
      have := input.hi
      exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold ChildSlots; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
        (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
    exact ⟨one left,one right⟩
  obtain ⟨v,r,ret,result⟩ := Ulib.strcmp_ret ⟨w.ready,w.rip,p.wide,ok.code Ulib.strcmpFound⟩ layout src
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (ChildSlots s) := ret.mem.symm ▸ d
  refine ⟨v,⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    (p.path.join (walk_one w.step)).join ret.path.path,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,ch,by rw [dword,ret.value,low32]; exact result,saved⟩
  · intro j h; left; unfold ChildSlots at h; omega
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
