import Harness.Proofs.ServiceDecodeAddOps
import Harness.Proofs.ServiceDecodeEmitRecords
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

def LocalSpan (s : X86.State σ) (P : Nat → Prop) (j : Nat) :=
  ((stackPtr s).toNat ≤ j+72 ∧ j+48 < (stackPtr s).toNat) ∨ P j

structure CalleeArgs (s : X86.State σ) : Prop where
  loaded : Loaded s.external
  room : FrameRoom s
  target : (stackTop s).toNat < memoryLimit σ

structure Callee (s t : X86.State σ) (pc : Nat) (P : Nat → Prop) : Prop where
  args : CalleeArgs s
  ready : ReadyToStep t
  rip : t.RIP = pcAt pc
  wide : 0x100100000 ≤ memoryLimit σ
  path : Walk s t
  delta : Changed (savedMemory s 6) t.external (LocalSpan s P)
  bp : gpr t 5 = slotSP s 1
  sp : stackPtr t = slotSP s 7

abbrev Nowhere : Nat → Prop := fun _ => False

def ChildSlots (s : X86.State σ) (j : Nat) :=
  (stackPtr s).toNat ≤ j+72 ∧ j+56 < (stackPtr s).toNat

structure CText (m : σ) (x : Word) (bs : Bytes) : Prop where
  lo : 0x1009e7770 ≤ x.toNat
  hi : x.toNat + bs.length < 0x100de7770
  clean : 0 ∉ bs
  bytes : Resident m x (bs ++ [0])

theorem Callee.later (p : Callee s t i P) (q : Cursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) :
    Callee s u j P :=
  ⟨p.args,q.ready,q.rip,p.wide,p.path.join q.path,q.mem.symm ▸ p.delta,
    bp.trans p.bp,sp.trans p.sp⟩

theorem Callee.widen (p : Callee s t i P) (inc : ∀ j, P j → Q j) : Callee s t i Q :=
  { p with delta := p.delta.widen (fun k h => Or.imp_right (inc k) h) }

theorem Callee.spNat (p : Callee s t i P) :
    (stackPtr t).toNat = (stackPtr s).toNat - 56 := by
  rw [p.sp,p.args.room.sp 7 (by decide)]

variable [Separate σ]

theorem Callee.total (p : Callee s t pc P) :
    Changed s.external t.external (fun j => Spills s 9 j ∨ P j) :=
  ((changeSaved p.args.room 6 (by decide)).widen
    (by intro j h; left; unfold Spills at *; omega)).trans
    (p.delta.widen (by intro j h; exact h.imp_left (by unfold Spills; intros; omega)))

theorem Callee.loaded (p : Callee s t pc P) : Loaded t.external :=
  p.total.live p.args.loaded

theorem Callee.site (p : Callee s t pc P) (f : c.found image) :
    Binary.Site c t pc := ⟨p.ready,p.rip,p.wide,p.loaded.code f⟩

theorem Callee.layout (p : Callee s t pc P)
    (off : ∀ j, (stackPtr s).toNat ≤ j+48 → j < (stackPtr s).toNat+8 → ¬ P j) :
    ToolsArgs.ReturnLayout s t.external :=
  restore p.args.room p.args.loaded p.args.target p.delta
    (by intro j low hi; exact fun w => off j low hi (w.resolve_left (by omega)))

theorem Callee.pushRoom (p : Callee s t pc P) : DataWritable t (pushAddr t) 8 := by
  obtain ⟨low,high⟩ := p.args.room
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  exact p.loaded.write (.inr (.inl (by omega)))

theorem Callee.store (p : Callee s t pc P) {bits : Nat} {value : BitVec bits}
    (w : PutBlock t u j x value) (whereAt : Area x (bits/8))
    (fit : ∀ k, SpanAt x (bits/8) k → LocalSpan s P k) (whole : bits%8 = 0) (small : bits ≤ 128) :
    Callee s u j P ∧ Changed t.external u.external (SpanAt x (bits/8)) ∧
      memLoad u.external x bits = value := by
  have ch : Changed t.external u.external (SpanAt x (bits/8)) := by
    rw [w.mem]; unfold Area at whereAt
    exact change _ _ _ (by omega)
  refine ⟨⟨p.args,w.ready,w.rip,p.wide,p.path.join (walk_one w.next),p.delta.trans (ch.widen fit),
    by rw [w.regs]; exact p.bp,by change gpr u 4 = _; rw [w.regs]; exact p.sp⟩,ch,?_⟩
  rw [w.mem]; exact p.loaded.self (s := t) _ _ whereAt whole small

theorem Callee.enter (args : CalleeArgs s) (pa : ToolsArgs.Saving c s t i 6)
    (bp : gpr t 5 = slotSP s 1) (w : Pushed t u j x) : Callee s u j Nowhere := by
  have ptr : pushAddr t = slotSP s 7 := by rw [pushAddr,pa.sp]; rfl
  have atPtr : (pushAddr t).toNat = (stackPtr s).toNat - 56 := by
    rw [ptr,args.room.sp 7 (by decide)]
  obtain ⟨low,high⟩ := args.room
  refine ⟨args,w.ready,w.rip,pa.wide,pa.path.path.join (walk_one w.step),?_,
    (w.keep 5 (by decide)).trans bp,w.sp.trans ptr⟩
  rw [w.mem,pa.mem]
  exact (change _ _ _ (by omega)).widen (by unfold SpanAt LocalSpan; intros; omega)

theorem Callee.strlen [StackModel σ] (p : Callee s t i P) (w : Pushed t u 0xc8 (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ) (input : CText t.external (gpr t 7) bs) :
    ∃ v, Callee s v j P ∧ Changed t.external v.external (ChildSlots s) ∧
      gpr v 0 = BitVec.ofNat 64 bs.length ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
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
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strlenFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u → ToolsArgs.CStringAt t' (gpr u 7) bs := by
    have := input.lo
    have := input.hi
    intro t' mem
    have live : Loaded t'.external := mem.symm ▸ d.live p.loaded
    rw [w.keep 7 (by decide)]
    exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold ChildSlots; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
      (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
  obtain ⟨v,ret⟩ := Ulib.strlen_ret ⟨w.ready,w.rip,p.wide,ok.code Ulib.strlenFound⟩ layout src
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (ChildSlots s) := ret.mem.symm ▸ d
  refine ⟨v,⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    (p.path.join (walk_one w.step)).join ret.path.path,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,ch,ret.value,saved⟩
  · intro j h; left; unfold ChildSlots at h; omega
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]

end JobChannel.HTTPS.Agent.ServiceElf.Decode
