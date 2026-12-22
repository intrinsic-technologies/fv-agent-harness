import Harness.Proofs.ServiceHistoryCursor
import Harness.Proofs.ServiceHistoryEatSites

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat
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
variable {pat : Bytes} {p : Word} {result : Option Bytes}

structure Args (s : X86.State σ) (p : Word) (xs pat : Bytes) : Prop where
  start : Start s
  view : View s.external (gpr s 7) p xs
  above : (stackPtr s).toNat + 8 ≤ (gpr s 7).toNat
  pattern : Buffer s.external (gpr s 6) pat
  safe : ∀ j, (gpr s 6).toNat ≤ j → j < (gpr s 6).toNat + pat.length → ¬ Below s 56 j
  size : pat.length < 2^32
  length : dword s 2 = word32 pat.length

def Writes (s : X86.State σ) (j : Nat) := Below s 56 j ∨ Span (gpr s 7) 12 j

def verdict (r : Option Bytes) : Word := if r.isSome then 1 else 0

def After (m : σ) (cur p : Word) (xs pat : Bytes) : Option Bytes → Prop
  | none => View m cur p xs
  | some ys => View m cur (bump p pat.length) ys

structure Done (s t : X86.State σ) (p : Word) (xs pat : Bytes) (r : Option Bytes) : Prop where
  back : Back s t (verdict r) (gpr t 2)
  delta : Delta s.external t.external (Writes s)
  view : After t.external (gpr s 7) p xs pat r

structure Point (s t : X86.State σ) (pc : Nat) : Prop extends Binary.Site code t pc where
  path : Walk s t
  saved : Saved s t.external false 5
  delta : Delta s.external t.external (Below s 56)
  sp : stackPtr t = slotSP s 5
  stable : gpr t 13 = gpr s 13

theorem Point.later (h : Point s t i) (k : Cursor code t u j)
    (sp : gpr u 4 = gpr t 4) (same : gpr u 13 = gpr t 13) : Point s u j :=
  ⟨k.toSite,h.path.join k.path,k.mem.symm ▸ h.saved,k.mem.symm ▸ h.delta,
    sp.trans h.sp,same.trans h.stable⟩

theorem Point.view (h : Point s t i) (args : Args s p xs pat) :
    View t.external (gpr s 7) p xs :=
  args.view.below h.delta (by have := args.start.room; unfold Space at *; omega)
    (by have := args.above; omega)

theorem Point.frame (h : Point s t i) :
    (stackPtr t).toNat = (stackPtr s).toNat - 40 := by
  rw [h.sp]; exact h.saved.start.room.slot 5 (by decide)

theorem Point.compare (h : Point s t i) (r : CallResult code t u j (Below t 16)) : Point s u j := by
  have eq := h.frame
  have sp := h.saved.start.room
  unfold Space at sp
  refine ⟨r.toSite,h.path.join r.path,h.saved.later r.delta (by decide) ?_,
    h.delta.trans (r.delta.widen ?_),r.sp.trans h.sp,(r.saved 13 (by decide)).trans h.stable⟩
  · unfold Below; intros; omega
  · unfold Below; intros; omega

variable [StackModel σ]

theorem finish (h : Binary.Site code t 0x2a50) (path : Walk s t)
    (saved : Saved s t.external false 5) (sp : stackPtr t = slotSP s 5)
    (stable : gpr t 13 = gpr s 13) (delta : Delta s.external t.external (Writes s))
    (view : After t.external (gpr s 7) p xs pat result)
    (value : gpr t 3 = verdict result) : ∃ u, Done s u p xs pat result := by
  obtain ⟨a,pa,ga⟩ := at2a50 h.start
  have exit : Exit code s a 0x2a52 false 5 t.external (verdict result) (gpr a 2) := by
    refine ⟨pa.toSite,path.join pa.path,saved,pa.mem,?_,?_,?_,rfl⟩
    · change gpr a 4 = _; rw [ga]; exact sp
    · intro r hr off
      have neq : ∀ i : Fin 5, r ≠ reg false i.val := fun i => off _ i.isLt
      have eq := (show ∀ j ∈ preserved, (∀ i : Fin 5, j ≠ reg false i.val) → j = 13
        by decide) r hr neq
      rw [eq,ga]; exact stable
    · rw [ga,dword,value]; cases result <;> rfl
  obtain ⟨u,back,mem⟩ := restore exit
  exact ⟨u,back.size.symm ▸ back,mem.symm ▸ delta,mem.symm ▸ view⟩

theorem Point.mismatch (h : Point s t 0x2a50) (args : Args s p xs pat)
    (z : gpr t 3 = 0) : ∃ u, Done s u p xs pat none :=
  finish h.toSite h.path h.saved h.sp h.stable (h.delta.widen (fun _ ok => .inl ok))
    (h.view args) z

variable [Separate σ]

theorem Point.matched (h : Point s t 0x2a44) (args : Args s p (pat ++ ys) pat)
    (loc : gpr t 15 = gpr s 7) (size : gpr t 12 = word pat.length)
    (len : gpr t 14 = word pat.length) : ∃ u, Done s u p (pat ++ ys) pat (some ys) := by
  have v := h.view args
  have l := h.saved.live
  have zero (z : Word) : z + 0 = z := BitVec.add_zero _
  obtain ⟨a,w⟩ := at2a44 h.toSite l (by rw [loc,zero]; exact v.pointer)
  have first : a.external = memStore t.external (gpr s 7) (p + word pat.length) := by
    rw [w.mem,loc,zero,v.ptr,size]
  have d : Delta t.external a.external (Span (gpr s 7) 8) :=
    first.symm ▸ storeDelta _ t _ v.pointer
  have live := d.live l
  have site : Binary.Site code a 0x2a47 := ⟨w.ready,w.rip,h.wide,live.code found⟩
  obtain ⟨b,w'⟩ := at2a47 site live (by rw [w.regs,loc]; exact v.count)
  have e : b.external = memStore (memStore t.external (gpr s 7) (p + word pat.length))
      (gpr s 7 + 8) (word32 ys.length) := by
    have pos := v.next
    have hi := v.stack
    have read := d.load (gpr s 7 + 8) 32 (by omega) (by unfold Span; intros; omega)
    have n : dword a 14 = word32 pat.length := by
      rw [dword,w.regs,len,shrink32 args.size]
    rw [w'.mem,w.regs,loc,read,v.len,n,first,List.length_append,
      Controller.UTF8.lower (by omega) args.size,Nat.add_sub_cancel_left]
  obtain ⟨next,update⟩ := v.update l t e
  have newSaved := h.saved.later update (by decide)
    (by have := args.above; unfold Span; intros; omega)
  have k : Binary.Site code b 0x2a4b := ⟨w'.ready,w'.rip,h.wide,newSaved.live.code found⟩
  obtain ⟨u,pu,gu⟩ := at2a4b k.start
  have path := ((h.path.join (walk_one w.next)).join (walk_one w'.next)).join pu.path
  have delta : Delta s.external b.external (Writes s) :=
    (h.delta.widen (fun _ ok => .inl ok)).trans (update.widen (fun _ ok => .inr ok))
  refine finish pu.toSite path (pu.mem.symm ▸ newSaved) ?_ ?_ (pu.mem.symm ▸ delta)
    (pu.mem.symm ▸ next) ?_
  · change gpr u 4 = _; rw [gu,w'.regs,w.regs]; exact h.sp
  · rw [gu,w'.regs,w.regs]; exact h.stable
  · rw [gu]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat
