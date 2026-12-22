import Harness.Proofs.ServiceHistoryMemory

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

def reg (full : Bool) (k : Nat) : Reg :=
  ToolsArgs.savedIndex (if !full && 3 ≤ k then k+1 else k)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {full : Bool} {pc : Nat} {rax rdx : Word}

def Spilled (s : X86.State σ) (k j : Nat) :=
  (stackPtr s).toNat - k*8 ≤ j ∧ j < (stackPtr s).toNat

structure Start (s : X86.State σ) : Prop where
  room : Space s 128
  layout : Layout s.external
  target : (stackTop s).toNat < memoryLimit σ

structure Saved (s : X86.State σ) (m : σ) (full : Bool) (k : Nat) : Prop where
  start : Start s
  live : Layout m
  top : memLoad m (stackPtr s) 64 = stackTop s
  values : ∀ i, i < k → memLoad m (slotSP s (i+1)) 64 = gpr s (reg full i)

theorem Saved.later (h : Saved s m full k) (d : Delta m m' P) (lim : k ≤ 6)
    (free : ∀ j, (stackPtr s).toNat - k*8 ≤ j → j < (stackPtr s).toNat + 8 → ¬ P j) :
    Saved s m' full k := by
  have room := h.start.room
  have hi := room.2
  refine ⟨h.start,d.live h.live,?_,?_⟩
  · rw [d.load _ _ (by omega) (by intros; apply free <;> omega),h.top]
  intro i lt
  have eq := room.slot (i+1) (by omega)
  unfold Space at room
  rw [d.load _ _ (by omega) (by intros; apply free <;> omega),h.values i lt]

structure Saving (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat) : Prop
    extends Binary.Site c t pc where
  path : Walk s t
  saved : Saved s t.external full k
  delta : Delta s.external t.external (Spilled s k)
  sp : stackPtr t = slotSP s k
  keep : ∀ r, r ≠ 4 → r ≠ 5 → gpr t r = gpr s r

theorem beginSave (h : Binary.Site c s pc) (st : Start s) : Saving c s s pc full 0 :=
  ⟨h,⟨0,.nil _⟩,⟨st,st.layout,rfl,by intro _ hi; omega⟩,.refl,rfl,fun _ _ _ => rfl⟩

theorem Saving.bp (h : Saving c s t pc full 1) (p : Cursor c t u i)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : Saving c s u i full 1 := by
  refine ⟨p.toSite,h.path.join p.path,p.mem.symm ▸ h.saved,p.mem.symm ▸ h.delta,?_,?_⟩
  · change gpr u 4 = _; rw [eq]; exact h.sp
  · intro r n m; rw [eq,setReg,ite_eq_right m,h.keep r n m]

variable [Separate σ]

theorem Saving.push [StackModel σ] (h : Saving c s t pc full k) (pin : c.found image)
    (lt : k < 6) (val : gpr t (reg full k) = gpr s (reg full k))
    (j len : Nat) {raw : Bytes}
    (step : StepEffect (DataPushPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (pushR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (writes : StepExact (DataPushPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (pushR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take raw.length = raw)
    (dest : pcAt pc + BitVec.ofNat 64 len = pcAt j) :
    ∃ u, Saving c s u j full (k+1) ∧ gpr u 5 = gpr t 5 := by
  have sp : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp]; rfl
  have room := h.saved.start.room
  have pos := room.slot (k+1) (by omega)
  unfold Space at room
  have ok : Writable (pushAddr t) 8 := .inr (by rw [sp]; omega)
  obtain ⟨u,p⟩ := h.toSite.pushReg (h.saved.live.write ok) j (reg full k) len step writes base bytes dest
  have d : Delta t.external u.external (Span (pushAddr t) 8) :=
    p.mem.symm ▸ storeDelta _ t _ ok
  have old := h.saved.later d (by omega) (by unfold Span; rw [sp]; intros; omega)
  refine ⟨u,⟨⟨p.ready,p.rip,h.wide,old.live.code pin⟩,h.path.join (walk_one p.step),
    ⟨old.start,old.live,old.top,?_⟩,?_,p.sp.trans sp,?_⟩,p.keep 5 (by decide)⟩
  · intro i hi
    by_cases e : i = k
    · subst i; rw [← sp,p.slot,val]
    exact old.values i (by omega)
  · exact (h.delta.widen (by unfold Spilled; intros; omega)).trans
      (d.widen (by unfold Span Spilled; rw [sp]; intros; omega))
  · intro r n m; rw [p.keep r (by simpa using n),h.keep r n m]

structure Back (s t : X86.State σ) (rax rdx : Word) : Prop where
  path : Walk s t
  rip : t.RIP = stackTop s
  ready : ReadyToStep t
  sp : stackPtr t = stackPtr s + 8
  saved : ∀ r ∈ preserved, gpr t r = gpr s r
  value : gpr t 0 = rax
  size : gpr t 2 = rdx

structure Exit (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat)
    (m : σ) (rax rdx : Word) : Prop extends Binary.Site c t pc where
  path : Walk s t
  saved : Saved s m full k
  mem : t.external = m
  sp : stackPtr t = slotSP s k
  stable : ∀ r ∈ preserved, (∀ i, i < k → r ≠ reg full i) → gpr t r = gpr s r
  value : gpr t 0 = rax
  size : gpr t 2 = rdx

omit [Separate σ] in
theorem Exit.pop (h : Exit c s t pc full (k+1) m rax rdx)
    (lt : k < 6) (j len : Nat) {raw : Bytes}
    (step : StepEffect (DataPopPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (popR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (writes : StepExact (DataPopPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (popR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take raw.length = raw)
    (dest : pcAt pc + BitVec.ofNat 64 len = pcAt j) :
    ∃ u, Exit c s u j full k m rax rdx := by
  have room := h.saved.start.room
  have pos := room.slot (k+1) (by omega)
  unfold Space at room
  have top : stackTop t = gpr s (reg full k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,h.sp,h.saved.values _ (by omega)]
  have rd := h.saved.live.input t h.mem (stackPtr t) 8 (.inl (.inr (by rw [h.sp]; omega)))
  obtain ⟨u,ready,rip,p⟩ := h.toSite.popReg rd j (reg full k) len step writes base bytes dest
  obtain ⟨nz,nd⟩ := (show ∀ f : Bool, ∀ i : Fin 6, (0 : Reg) ≠ reg f i.val ∧
    (2 : Reg) ≠ reg f i.val by decide) full ⟨k,lt⟩
  refine ⟨u,⟨ready,rip,h.wide,CodeIn.of_external_eq p.mem h.text⟩,h.path.join (walk_one p.step),
    ⟨h.saved.start,h.saved.live,h.saved.top,fun i hi => h.saved.values i (by omega)⟩,
    p.mem.trans h.mem,?_,?_,(p.keep 0 (by simp; exact nz)).trans h.value,
    (p.keep 2 (by simp; exact nd)).trans h.size⟩
  · rw [p.rsp,h.sp,slotSP]; exact BitVec.sub_add_cancel _ _
  · intro r hr prev
    by_cases e : r = reg full k
    · rw [e]; exact p.set.trans top
    have ns := (show ∀ j ∈ preserved, j ≠ 4 by decide) r hr
    rw [p.keep r (by simp; exact ⟨ns,e⟩)]
    apply h.stable r hr
    intro i hi
    by_cases eq : i = k
    · exact eq.symm ▸ e
    exact prev i (by omega)

omit [Separate σ] in
theorem Exit.leave [StackModel σ] (h : Exit c s t pc full 0 m rax rdx)
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take 1 = [0xc3]) :
    ∃ u, Back s u rax rdx ∧ u.external = m := by
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,sp,h.saved.top]
  have room := h.saved.start.room
  unfold Space at room
  have rd := h.saved.live.input t h.mem (stackPtr t) 8 (.inl (.inr (by rw [sp]; omega)))
  obtain ⟨u,r⟩ := Binary.ret h.toSite rd (by rw [top]; exact h.saved.start.target) base bytes
  refine ⟨u,⟨h.path.join (walk_one r.step),r.rip.trans top,r.ready,by rw [r.rsp,sp],
    ?_,(r.keep 0 (by decide)).trans h.value,(r.keep 2 (by decide)).trans h.size⟩,r.mem.trans h.mem⟩
  intro d hd
  have ns := (show ∀ j ∈ preserved, j ≠ 4 by decide) d hd
  rw [r.keep d (by simpa using ns),h.stable d hd (by intro _ hi; omega)]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
