import Harness.Proofs.HighTextEatSites
import Harness.Proofs.HighAdmitProtectedCall

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)
open Transport (CertWalk ProtectedWalk SafeReturn)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {pat : Bytes} {p : Word} {result : Option Bytes}

structure ProtectedPoint (s t : X86.State σ) (pc : Nat) : Prop extends Point s t pc where
  guard : ProtectedWalk s t
  safe : SafeReturn (stackTop s)

theorem ProtectedPoint.later (h : ProtectedPoint s t i) (k : PrivateCursor code t u j)
    (sp : gpr u 4 = gpr t 4) (same : gpr u 13 = gpr t 13) : ProtectedPoint s u j :=
  ⟨h.toPoint.later k.toCursor sp same,h.guard.join k.secure,h.safe⟩

theorem ProtectedPoint.compare (h : ProtectedPoint s t i) (r : ProtectedCallResult code t u j (Below t 16)) :
    ProtectedPoint s u j :=
  ⟨h.toPoint.compare r.toCallResult,h.guard.join r.guard,h.safe⟩

variable [StackModel σ]

theorem finish (h : Binary.Site code t 0x2a50) (path : ProtectedWalk s t) (safe : SafeReturn (stackTop s))
    (saved : Saved s t.external false 5) (sp : stackPtr t = slotSP s 5)
    (stable : gpr t 13 = gpr s 13) (delta : Delta s.external t.external (Writes s))
    (view : After t.external (gpr s 7) p xs pat result)
    (value : gpr t 3 = verdict result) : ∃ u, Done s u p xs pat result ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨a,pa,ga⟩ := step2a50 (PrivateCursor.start h)
  have exit : ProtectedExit code s a 0x2a52 false 5 t.external (verdict result) (gpr a 2) := by
    refine ⟨⟨pa.toSite,path.walk.forget.join pa.path,saved,pa.mem,?_,?_,?_,rfl⟩,path.join pa.secure,safe⟩
    · change gpr a 4 = _; rw [ga]; exact sp
    · intro r hr off
      have neq : ∀ i : Fin 5, r ≠ reg false i.val := fun i => off _ i.isLt
      have eq := (show ∀ j ∈ preserved, (∀ i : Fin 5, j ≠ reg false i.val) → j = 13
        by decide) r hr neq
      rw [eq,ga]; exact stable
    · rw [ga,dword,value]; cases result <;> rfl
  obtain ⟨u,back,mem,walk,held⟩ := restoreFrame exit
  exact ⟨u,⟨back.size.symm ▸ back,mem.symm ▸ delta,mem.symm ▸ view⟩,walk,held⟩

theorem ProtectedPoint.mismatch (h : ProtectedPoint s t 0x2a50) (args : Args s p xs pat)
    (z : gpr t 3 = 0) : ∃ u, Done s u p xs pat none ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) :=
  finish h.toSite h.guard h.safe h.saved h.sp h.stable (h.delta.widen (fun _ ok => .inl ok))
    (h.view args) z

variable [Separate σ]

theorem ProtectedPoint.matched (h : ProtectedPoint s t 0x2a44) (args : Args s p (pat ++ ys) pat)
    (loc : gpr t 15 = gpr s 7) (size : gpr t 12 = word pat.length)
    (len : gpr t 14 = word pat.length) : ∃ u, Done s u p (pat ++ ys) pat (some ys) ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  have v := h.view args
  have l := h.saved.live
  have zero (z : Word) : z + 0 = z := BitVec.add_zero _
  obtain ⟨a,w⟩ := step2a44 h.toSite l (by rw [loc,zero]; exact v.pointer)
  have first : a.external = memStore t.external (gpr s 7) (p + word pat.length) := by
    rw [w.mem,loc,zero,v.ptr,size]
  have d : Delta t.external a.external (Span (gpr s 7) 8) :=
    first.symm ▸ storeDelta _ t _ v.pointer
  have live := d.live l
  have site : Binary.Site code a 0x2a47 := ⟨w.ready,w.rip,h.wide,live.code found⟩
  obtain ⟨b,w'⟩ := step2a47 site live (by rw [w.regs,loc]; exact v.count)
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
  obtain ⟨u,pu,gu⟩ := step2a4b (PrivateCursor.start k)
  have firstStep := w.secure (by rw [loc,zero]; exact v.pointer)
  have countStep := w'.secure (by rw [w.regs,loc]; exact v.count)
  have path := h.guard.join (firstStep.join (countStep.join pu.secure))
  have delta : Delta s.external b.external (Writes s) :=
    (h.delta.widen (fun _ ok => .inl ok)).trans (update.widen (fun _ ok => .inr ok))
  refine finish pu.toSite path h.safe (pu.mem.symm ▸ newSaved) ?_ ?_ (pu.mem.symm ▸ delta)
    (pu.mem.symm ▸ next) ?_
  · change gpr u 4 = _; rw [gu,w'.regs,w.regs]; exact h.sp
  · rw [gu,w'.regs,w.regs]; exact h.stable
  · rw [gu]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Eat.Checked
