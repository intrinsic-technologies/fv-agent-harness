import Harness.Proofs.HighAdmitProtectedCompare

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Transport (ProtectedWalk SafeReturn protectedMemcmpRet)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}

structure ProtectedCallResult (c : Region) (s t : X86.State σ) (pc : Nat) (P : Nat → Prop) : Prop
    extends CallResult c s t pc P where
  guard : ProtectedWalk s t

variable [Separate σ]

theorem protectedCompareCall [StackModel σ] (w : CertPush s t 0x9e (pcAt j)) (pin : c.found image)
    (wide : 0x100100000 ≤ memoryLimit σ) (target : (pcAt j).toNat < memoryLimit σ)
    (l : Layout s.external) (room : Space s 16)
    (left : Buffer s.external (gpr s 7) xs) (right : Buffer s.external (gpr s 6) ys)
    (a : ∀ k, (gpr s 7).toNat ≤ k → k < (gpr s 7).toNat + xs.length → ¬ Below s 16 k)
    (b : ∀ k, (gpr s 6).toNat ≤ k → k < (gpr s 6).toNat + ys.length → ¬ Below s 16 k)
    (count : gpr s 2 = word xs.length) (len : xs.length = ys.length)
    (safe : SafeReturn (pcAt j) := by decide) (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedCallResult c s u j (Below s 16) ∧ (dword u 0 = 0 ↔ xs = ys) := by
  have pos := room.push (by decide)
  have rt : Space t 8 := by unfold Space at *; rw [w.sp]; omega
  have nt := rt.push (by decide)
  have call := callDelta w.toPushed room (by decide)
  have lt' := call.live l
  have top : stackTop t = pcAt j := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [w.sp,w.slot]
  have layout := lt'.lib rt (by rw [top]; exact target) Ulib.memcmpFound
  have dt : Delta s.external (libSpill t) (Below s 16) := by
    unfold Space at room rt
    rw [w.sp] at nt
    exact (call.widen (by unfold Below; intros; omega)).trans
      ((storeDelta _ t (gpr t 5) (x := pushAddr t) (.inr (by omega))).widen
        (by unfold Span Below; intros; omega))
  have src : ∀ u : X86.State σ, u.external = libSpill t →
      ByteSource u (gpr t 7) xs ∧ ByteSource u (gpr t 6) ys := by
    intro u eq
    have d : Delta s.external u.external (Below s 16) := eq.symm ▸ dt
    have live := d.live l
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    exact ⟨live.source (left.move d a).data left.range,live.source (right.move d b).data right.range⟩
  obtain ⟨u,r,ret,cert,ok⟩ := protectedMemcmpRet rt (by rw [top]; exact away)
    (by rw [top]; exact safe) ⟨w.ready,w.rip,wide,lt'.code Ulib.memcmpFound⟩
    layout src ((w.keep 2 (by decide)).trans count) (by have := left.limit; omega) len
  have delta : Delta s.external u.external (Below s 16) := ret.mem.symm ▸ dt
  refine ⟨u,⟨⟨⟨ret.ready,ret.rip.trans top,wide,(delta.live l).code pin⟩,
    (walk_one w.step).join ret.path.path,delta,?_,?_⟩,(w.secure room).join cert⟩,?_⟩
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel]
  · intro d hd
    have ns := (show ∀ e ∈ preserved, e ≠ 4 by decide) d hd
    rw [ret.saved d hd,w.keep d (by simpa using ns)]
  · rw [dword,ret.value,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    exact ok

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
