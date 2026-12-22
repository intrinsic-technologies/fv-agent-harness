import Harness.Proofs.Broker.Point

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
variable [DataModel σ] [StackModel σ] {i j : Nat} {root : X86.State σ}

def Kept (s t : X86.State σ) : Prop := ∀ r ∈ preserved, gpr t r = gpr s r

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
theorem Kept.d (e : Kept s t) (n : Reg) (ok : n ∈ preserved) :
    dword t n = dword s n := congrArg (BitVec.setWidth 32) (e n ok)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
theorem Kept.o (e : Kept s t) (n : Reg) (ok : n ∈ preserved) :
    octet t n = octet s n := congrArg (BitVec.setWidth 8) (e n ok)

private def response (s : X86.State σ) (ip : Word) (v : Word32) : X86.State σ :=
  {s with RIP := ip, GPR := Vector.set s.GPR 0 (v.setWidth 64)}

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [StackModel σ] in
private theorem response_keep (s : X86.State σ) (ip : Word) (v : Word32)
    (j : Reg) (nz : j ≠ 0) : gpr (response s ip v) j = gpr s j := by
  have h : j.toNat ≠ 0 := fun e => nz (BitVec.eq_of_toNat_eq e)
  change ((Vector.set s.GPR 0 (v.setWidth 64))[j.toNat]'j.isLt).setWidth 64 =
    (s.GPR[j.toNat]'j.isLt).setWidth 64
  rw [Vector.getElem_set_ne _ _ (Ne.symm h)]

omit [StackModel σ] in
private theorem witness (h : Point root s i) (sp : stackPtr t + 8 = stackPtr s)
    (keep : ∀ j, j ≠ 4 → gpr t j = gpr s j) : TotalReturn t := by
  intro v
  let w := response s (stackTop t) v
  have r : stackPtr w = stackPtr s := response_keep s _ _ 4 (by decide)
  refine ⟨w,⟨h.ready.of_fixedPart rfl rfl,rfl,r.trans sp.symm,?_,
    CodeIn.of_external_eq rfl h.bytes,?_⟩,?_⟩
  · intro j hj
    obtain ⟨nz,nsp⟩ := (show ∀ j ∈ preserved, j ≠ 0 ∧ j ≠ 4 by decide) j hj
    exact (response_keep _ _ _ j nz).trans (keep _ nsp).symm
  · unfold pushAddr
    rw [r]
    exact h.room.of_external_eq rfl
  · change (((Vector.set s.GPR 0 (v.setWidth 64))[0]).setWidth 64).setWidth 32 = v
    simp

theorem invoke (h : Point root s i) (j : Nat) (disp : Word32) (target : Nat)
    (bytes : (image.drop i).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (lands : branchTarget (pc i) 5 (disp.signExtend 64) = pcAt target)
    (ret : pc i + 5 = pc j) (lo : 0xb ≤ i) (hi : i < 0xcf)
    (low : (pcAt target).toNat < 0x100100000)
    {a : Action} {k : Word32 → Program}
    (op : actionAt (pcAt target) (dword s 7) (dword s 6) = some a)
    (next : ∀ t, Point t t j → Kept s t → Matches t (k (dword t 0)))
    (resume : 0x100000515 ≤ (pc j).toNat ∧ (pc j).toNat < 0x1000005d9 := by decide) :
    Matches root (.invoke a k) := by
  have code := h.toHere.part _ bytes
  have dest : (branchTarget (pc i) 5 (disp.signExtend 64)).toNat < memoryLimit σ := by
    rw [lands]; exact Nat.lt_of_lt_of_le low h.wide
  obtain ⟨v,step,ready,e⟩ := call_rel32_effect_step_data (pc i) disp dest
    s h.ready code ⟨h.rip,h.room⟩
  have sp := callEffect_stack e
  have keep : ∀ r, r ≠ 4 → gpr v r = gpr s r := by
    intro r ne
    exact e.agrees.agree (.reg r) (by simp [callEffect]; exact ne) rfl
  have hl : v.RIP = pcAt target := e.rip.trans lands
  have entry : called v = some a := by
    rw [called,hl,dword,dword,keep 7 (by decide),keep 6 (by decide)]
    exact op
  have mem := call_rel32_effect_exact_data (pc i) disp dest
    s h.ready code ⟨h.rip,h.room⟩ v step
  rw [callEffect,pushEffect_applyWrites_external] at mem
  have moved : Motion s v :=
    .push (pc i + 5) mem e.writes.1 (by rw [entry]; simp) sp.1
      (by rw [ret]; exact resume.1) (by rw [ret]; exact resume.2)
  refine h.back (.step (h.insideAt lo hi) step moved
    (.call ready entry (witness h sp.2 keep) ?_))
  · intro t after
    refine next t (beginAt ⟨after.ready,after.rip.trans (sp.1.trans ret),h.wide,after.loaded⟩ after.slot) ?_
    intro r member
    exact (after.saved r member).trans (keep r (fun eq => by subst r; revert member; decide))

variable {k : Word32 → Program}

theorem call2a (h : Point root s 0x2a)
    (next : ∀ t, Point t t 0x2f → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke .input k) :=
  invoke h 0x2f 0xfffffb74 0x0ad rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call53 (h : Point root s 0x53)
    (next : ∀ t, Point t t 0x58 → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke (.protect (dword s 7).toNat (dword s 6)) k) :=
  invoke h 0x58 0xfffffc3f 0x1a1 rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call58 (h : Point root s 0x58)
    (next : ∀ t, Point t t 0x5d → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke .send k) :=
  invoke h 0x5d 0xfffffde5 0x34c rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call6a (h : Point root s 0x6a)
    (next : ∀ t, Point t t 0x6f → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke (.receive (dword s 7).toNat) k) :=
  invoke h 0x6f 0xfffffdfa 0x373 rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call73 (h : Point root s 0x73)
    (next : ∀ t, Point t t 0x78 → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke .authenticate k) :=
  invoke h 0x78 0xfffffe92 0x414 rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call7c (h : Point root s 0x7c)
    (next : ∀ t, Point t t 0x81 → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke .size k) :=
  invoke h 0x81 0xfffffe96 0x421 rfl rfl rfl (by decide) (by decide) (by decide) rfl next

theorem call8e (h : Point root s 0x8e)
    (next : ∀ t, Point t t 0x93 → Kept s t → Matches t (k (dword t 0))) :
    Matches root (.invoke (.deliver (dword s 7)) k) :=
  invoke h 0x93 0xfffffef6 0x493 rfl rfl rfl (by decide) (by decide) (by decide) rfl next

end JobChannel.Broker.Linked
