import Harness.Proofs.ForkGate

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes
variable {depth : Nat} {s : Fin 16} {a : Word}

def ExecScratch (base x : Word) :=
  StackPart base x ∨ (0x210b10 ≤ x.toNat ∧ x.toNat < 0x211d60)

def ExecWrites (base x : Word) :=
  StackPart base x ∨ x.toNat < 0x1200000 ∨ 0x1600000 ≤ x.toNat

def ImageWrites (sp : Word) (s : Fin 16) (x : Word) :=
  StackPart sp x ∨ ProcRange s 0 688 x ∨ ProcRange s 716 776 x ∨
  (0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1fc) ∨
  (0x210b10 ≤ x.toNat ∧ x.toNat < 0x211d60) ∨ 0x1600000 ≤ x.toNat

def ExecExitWrites (sp : Word) (s : Fin 16) (x : Word) :=
  FdLifecycleMask sp s x ∨ ProcRange s 688 704 x ∨ ProcRange s 716 776 x ∨
  (0x20d1f8 ≤ x.toNat ∧ x.toNat < 0x20d1fc)

def ImageCommitCb (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ (k : Nat) (sp bp : Word) (s : Fin 16),
    Reached r k root 0x2016d0 →
    reg (stage r k) 4 = sp → Contains (r.state k).cpu.external sp 0x201c36 →
    Space (r.state k).cpu.external sp depth →
    reg (stage r k) 7 = Roles.procAddr s →
    reg (stage r k) 6 = bp + (0xb0#8).signExtend 64 →
    reg (stage r k) 2 = bp + (0x98#8).signExtend 64 →
    ∃ l v, SyscallResult r k l root 0x201c36 sp v (ImageWrites sp s)

def ProcExitCb (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ (k : Nat) (sp : Word) (s : Fin 16),
    Reached r k root 0x200f70 →
    reg (stage r k) 4 = sp → Contains (r.state k).cpu.external sp 0x201c48 →
    Space (r.state k).cpu.external sp depth →
    reg (stage r k) 7 = Roles.procAddr s → reg (stage r k) 6 = 9 →
    LiveTables (r.state k).cpu.external → FdValidTable (r.state k).cpu.external s →
    PipeIdxValid (r.state k).cpu.external →
    ∃ l, OfilePutResult r k l root 0x201c48 sp (ExecExitWrites sp s) ∧
      (∀ j, fdOfile (r.state l).cpu.external s j = 0)

theorem scratchAuthority (fl : Flow r k l (ExecScratch a)) :
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external := by
  apply sameAuthority_of_flow fl
  intro t x hx
  unfold ProcRange at hx
  rintro (hs | hw)
  · have := hs.1; omega
  · omega

theorem scratchFds (fl : Flow r k l (ExecScratch a)) :
    SameFds (r.state k).cpu.external (r.state l).cpu.external := by
  apply sameFds_of_flow fl
  intro t x hx
  unfold ProcRange at hx
  rintro (hs | hw)
  · have := hs.1; omega
  · omega

theorem pipeIdx_of_flow (fl : Flow r k l P)
    (off : ∀ x, AllOfileBytes x → ¬ P x) (hv : PipeIdxValid (r.state k).cpu.external) :
    PipeIdxValid (r.state l).cpu.external := by
  intro idx hr hk
  have hb := ofileAddr_bounds idx
  have eq : ∀ n, n ≤ 8 →
      memLoad (r.state l).cpu.external (ofileAddr idx + BitVec.ofNat 64 n) 32 =
      memLoad (r.state k).cpu.external (ofileAddr idx + BitVec.ofNat 64 n) 32 := by
    intro n hn
    have := small_add (a := ofileAddr idx) (i := n) (by omega)
    apply flowMemLoadEq fl _ _ (by omega)
    intro b h
    have := small_add (a := ofileAddr idx + BitVec.ofNat 64 n) (i := b) (by omega)
    exact off _ ⟨by omega, by omega⟩
  have refs : ofileRefs (r.state l).cpu.external idx = ofileRefs (r.state k).cpu.external idx := by
    have := eq 0 (by decide); rwa [BitVec.add_zero] at this
  have kind : ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx := eq 4 (by decide)
  have ix : ofileIdx (r.state l).cpu.external idx = ofileIdx (r.state k).cpu.external idx := eq 8 (by decide)
  rw [ix]; exact hv idx (refs ▸ hr) (kind ▸ hk)

theorem scratchPipes (fl : Flow r k l (ExecScratch a)) (hv : PipeIdxValid (r.state k).cpu.external) :
    PipeIdxValid (r.state l).cpu.external := by
  apply pipeIdx_of_flow fl _ hv
  intro x hx
  unfold AllOfileBytes at hx
  rintro (hs | hw)
  · have := hs.1; omega
  · omega

theorem scratchStack {b : Word} (le : b.toNat ≤ a.toNat) (fl : Flow r k l (StackPart b)) :
    Flow r k l (ExecScratch a) :=
  fl.allow fun _ hs => .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 le⟩

theorem scratchWrites (fl : Flow r k l (ExecScratch a)) :
    Flow r k l (ExecWrites a) :=
  fl.allow fun _ h => h.elim Or.inl fun hw => .inr (.inl (by omega))

theorem execAbove (fl : Flow r k l (ExecWrites a)) (low : 0x1200000 ≤ a.toNat) :
    Pipes.Above (r.state l).cpu.external (r.state k).cpu.external a := by
  intro x lo hi
  apply fl.frame _ (.inl hi)
  rintro (hs | hw | hh)
  · have := hs.2; omega
  · omega
  · omega

private theorem lifeWrites {x : Word} (le : sp.toNat ≤ a.toNat)
    (h : FdLifecycleMask sp s x) : ExecWrites a x := by
  rcases h with hs | hf | ho | hp | hr
  · exact .inl ⟨hs.1, Nat.lt_of_lt_of_le hs.2 le⟩
  · have := procFdBytes_bounds s hf; exact .inr (.inl (by omega))
  · unfold AllOfileBytes at ho; exact .inr (.inl (by omega))
  · unfold AllPipeBytes at hp; exact .inr (.inl (by omega))
  · unfold RamfsBytes at hr; exact .inr (.inl (by omega))

def ExecClosed (m m' : Ram) (s : Fin 16) : Prop :=
  (∀ j, (fdFlags m s j &&& 3#8) ≠ 0#8 → fdOfile m' s j = 0) ∧
  (∀ t, t ≠ s → ∀ j, fdOfile m' t j = fdOfile m t j ∧ fdFlags m' t j = fdFlags m t j)

theorem ExecClosed.before {m₀ : Ram} (h : ExecClosed m m' s) (eq : SameFds m₀ m) :
    ExecClosed m₀ m' s := by
  refine ⟨fun j z => h.1 j (by rw [(eq s j).2]; exact z), fun t ne j => ?_⟩
  exact ⟨(h.2 t ne j).1.trans (eq t j).1, (h.2 t ne j).2.trans (eq t j).2⟩

theorem ExecClosed.after {m'' : Ram} (h : ExecClosed m m' s) (eq : SameFds m' m'') :
    ExecClosed m m'' s :=
  ⟨fun j z => (eq s j).1.trans (h.1 j z),
   fun t ne j => ⟨(eq t j).1.trans (h.2 t ne j).1, (eq t j).2.trans (h.2 t ne j).2⟩⟩

structure ExecFacts (m : Ram) (s : Fin 16) : Prop where
  live : LiveTables m
  valid : FdValidTable m s
  pipes : PipeIdxValid m
  confined : ConfinedFds m

theorem ExecFacts.scratch (h : ExecFacts (r.state k).cpu.external s) (fl : Flow r k l (ExecScratch a)) :
    ExecFacts (r.state l).cpu.external s :=
  ⟨h.live.flow fl, (scratchFds fl).valid h.valid, scratchPipes fl h.pipes,
   (scratchFds fl).preserve h.confined⟩

private theorem imageFacts (fl : Flow r k l (ImageWrites sp s)) (le : sp.toNat ≤ a.toNat)
    (facts : ExecFacts (r.state k).cpu.external s) :
    Flow r k l (ExecWrites a) ∧
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external ∧
    SameFds (r.state k).cpu.external (r.state l).cpu.external ∧
    ExecFacts (r.state l).cpu.external s := by
  have fds := sameFds_of_flow fl (by
    intro t x hx
    unfold ImageWrites StackPart ProcRange at *
    omega)
  refine ⟨?_, ?_, fds, facts.live.flow fl, fds.valid facts.valid, ?_, fds.preserve facts.confined⟩
  · apply fl.allow
    intro x h
    unfold ExecWrites ImageWrites StackPart ProcRange at *
    omega
  · apply sameAuthority_of_flow fl
    intro t x hx
    unfold ImageWrites StackPart ProcRange at *
    omega
  · apply pipeIdx_of_flow fl _ facts.pipes
    intro x hx
    unfold AllOfileBytes ImageWrites StackPart ProcRange at *
    omega

private theorem exitFacts (fl : Flow r k l (ExecExitWrites sp s)) (le : sp.toNat ≤ a.toNat)
    (c : ConfinedFds (r.state k).cpu.external)
    (zero : ∀ j, fdOfile (r.state l).cpu.external s j = 0) :
    Flow r k l (ExecWrites a) ∧
    SameAuthority (r.state k).cpu.external (r.state l).cpu.external ∧
    ConfinedFds (r.state l).cpu.external ∧ NoBootPipes (r.state l).cpu.external s ∧
    ExecClosed (r.state k).cpu.external (r.state l).cpu.external s := by
  have other : ∀ t, t ≠ s → ∀ j,
      fdOfile (r.state l).cpu.external t j = fdOfile (r.state k).cpu.external t j ∧
      fdFlags (r.state l).cpu.external t j = fdFlags (r.state k).cpu.external t j := by
    intro t ne j
    apply fdReadPreserved_of_flow fl
    intro b hb
    have := fdAddr_val t j
    have := small_add (a := fdAddr t j) (i := b) (by omega)
    rintro (h | h | h | h)
    · exact fdLifecycleMask_offOtherProcFd sp ne.symm j b hb h
    · unfold ProcRange at h; omega
    · unfold ProcRange at h; omega
    · omega
  have none : NoBootPipes (r.state l).cpu.external s := by
    intro j d wr; rw [zero]; omega
  refine ⟨?_, ?_, ?_, none, fun j _ => zero j, other⟩
  · apply fl.allow
    rintro x (h | h | h | h)
    · exact lifeWrites le h
    · unfold ProcRange at h; exact .inr (.inl (by omega))
    · unfold ProcRange at h; exact .inr (.inl (by omega))
    · exact .inr (.inl (by omega))
  · apply sameAuthority_of_flow fl
    intro t x hx
    unfold ExecExitWrites FdLifecycleMask StackPart ProcRange AllOfileBytes AllPipeBytes RamfsBytes at *
    have f : ¬ ProcFdBytes s x := by intro h; have := procFdBytes_bounds s h; omega
    rintro ((h | h | h | h | h) | h | h | h) <;> first | exact f h | omega
  · intro t j d wr he
    by_cases eq : t = s
    · subst t; exact False.elim (none j d wr he)
    rw [(other t eq j).1] at he
    rw [(other t eq j).2]
    exact c t j d wr he

structure Committed (m m' : Ram) (s : Fin 16) : Prop where
  same : SameAuthority m m'
  closed : ExecClosed m m' s
  none : NoBootPipes m' s
  confined : ConfinedFds m'

theorem Committed.before {m₀ : Ram} (h : Committed m m' s)
    (auth : SameAuthority m₀ m) (fd : SameFds m₀ m) : Committed m₀ m' s :=
  ⟨auth.trans h.same, h.closed.before fd, h.none, h.confined⟩

theorem Committed.after {m'' : Ram} (h : Committed m m' s)
    (auth : SameAuthority m' m'') (fd : SameFds m' m'') : Committed m m'' s :=
  ⟨h.same.trans auth, h.closed.after fd, fd.noBoot h.none, fd.preserve h.confined⟩

theorem Committed.still (h : Committed m (r.state k).cpu.external s) (st : Still r k l) :
    Committed m (r.state l).cpu.external s :=
  h.after (sameAuthority_of_flow (P := fun _ => False) (.plain st) (by intros; exact id))
    (sameFds_of_flow (P := fun _ => False) (.plain st) (by intros; exact id))

private theorem closePass (o : Ordinary r) (h : Reached r k root 0x202310)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp 0x201c26)
    (room : Space (r.state k).cpu.external sp (depth+4)) (hd : 3 ≤ depth)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (np : OfilePutNonPipe r root depth) :
    ∃ l, OfilePutResult r k l root 0x201c26 sp (FdLifecycleMask sp s) ∧
      ExecFacts (r.state l).cpu.external s ∧
      Committed (r.state k).cpu.external (r.state l).cpu.external s := by
  obtain ⟨l,res,spec,other,pv⟩ := fd_close_on_exec hd o h ptr top room (by decide)
    facts.live di facts.valid facts.pipes np
  have valid : FdValidTable (r.state l).cpu.external s := by
    intro j
    have t := spec j
    split at t
    · rw [t.1]; decide
    · rw [t.1]; exact facts.valid j
  have closed : ExecClosed (r.state k).cpu.external (r.state l).cpu.external s := by
    refine ⟨?_, other⟩
    intro j z
    have := spec j
    rw [ite_eq_left z] at this
    exact this.1
  have none : NoBootPipes (r.state l).cpu.external s := by
    intro j d wr he
    have t := spec j
    split at t
    · omega
    · rename_i unmarked
      rw [t.1] at he
      apply (facts.confined s j d wr he).2
      have z : fdFlags (r.state k).cpu.external s j &&& 3#8 = 0 := by
        by_cases e : fdFlags (r.state k).cpu.external s j &&& 3#8 = 0
        · exact e
        · exact False.elim (unmarked e)
      have mask : (fdFlags (r.state k).cpu.external s j &&& 3#8) &&& 2#8 =
          (fdFlags (r.state k).cpu.external s j &&& 2#8) := by
        rw [BitVec.and_assoc, show 3#8 &&& 2#8 = 2#8 from rfl]
      rw [← mask, z]; rfl
  have cf : ConfinedFds (r.state l).cpu.external := by
    intro t j d wr he
    by_cases eq : t = s
    · subst t; exact False.elim (none j d wr he)
    rw [(other t eq j).1] at he
    rw [(other t eq j).2]
    exact facts.confined t j d wr he
  exact ⟨l, res, ⟨facts.live.flow res.flow, valid, pv, cf⟩,
    sameAuthority_lifecycle res.flow, closed, none, cf⟩

theorem execClosePass (o : Ordinary r) (h : Reached r k root 0x201c1e)
    (ptr : reg (stage r k) 4 = sp) (le : sp.toNat ≤ a.toNat)
    (room : Space (r.state k).cpu.external sp (depth+5)) (hd : 3 ≤ depth)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (np : OfilePutNonPipe r root depth) :
    ∃ l, Reached r l root 0x201c26 ∧ reg (stage r l) 4 = sp ∧
      reg (stage r l) 3 = Roles.procAddr s ∧ reg (stage r l) 5 = reg (stage r k) 5 ∧
      Flow r k l (ExecWrites a) ∧ ExecFacts (r.state l).cpu.external s ∧
      Committed (r.state k).cpu.external (r.state l).cpu.external s := by
  have t := mov64RRStep o h 0x48 0xdf (by decide) rfl b201c1e
  have c := call o t.dest (by rw [t.other 4 (by decide), ptr]) (room.fst.transport t.still.frame)
    0x6ea b201c21 (by decide)
  have f : Flow r k (k+2) (ExecScratch a) :=
    scratchStack le ((Flow.plain t.still).trans (Flow.push c (sub8Bound room.fst)))
  obtain ⟨l,res,after,commit⟩ := closePass o c.dest c.ptr ⟨c.keep c.entry,c.top⟩
    (flowSpace f room.rest) hd ((c.regs 7 (by decide)).trans (t.val.trans bx)) (facts.scratch f) np
  have sub := sub8_le room.fst le
  exact ⟨l, res.dest, res.rsp.trans (BitVec.sub_add_cancel sp 8),
    (res.callee 3 (by decide) (by decide)).trans ((c.regs 3 (by decide)).trans ((t.other 3 (by decide)).trans bx)),
    (res.callee 5 (by decide) (by decide)).trans ((c.regs 5 (by decide)).trans (t.other 5 (by decide))),
    (scratchWrites f).trans (res.flow.allow fun _ => lifeWrites sub), after,
    commit.before (scratchAuthority f) (scratchFds f)⟩

theorem execInstall (o : Ordinary r) (h : Reached r k root 0x201c26)
    (ptr : reg (stage r k) 4 = sp) (le : sp.toNat ≤ a.toNat)
    (room : Space (r.state k).cpu.external sp (depth+1))
    (bx : reg (stage r k) 3 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (cb : ImageCommitCb r root depth) (prior : Committed m (r.state k).cpu.external s) :
    ∃ l v, Reached r l root 0x201c36 ∧ reg (stage r l) 4 = sp ∧
      reg (stage r l) 3 = Roles.procAddr s ∧ reg (stage r l) 0 = v ∧
      Flow r k l (ExecWrites a) ∧ ExecFacts (r.state l).cpu.external s ∧
      Committed m (r.state l).cpu.external s := by
  have t := lea64Step o h 0x48 (by decide) 6 (.base 5 (.d8 0xb0)) (by decide) rfl rfl b201c26
  have u := lea64Step o t.dest 0x48 (by decide) 2 (.base 5 (.d8 0x98)) (by decide) rfl rfl b201c2a
  have v := mov64RRStep o u.dest 0x48 0xdf (by decide) rfl b201c2e
  have st := (t.still.trans u.still).trans v.still
  have c := call o v.dest
    (by rw [v.other 4 (by decide), u.other 4 (by decide), t.other 4 (by decide), ptr])
    (room.fst.transport st.frame) 0xfffffa9a b201c31 (by decide)
  have f : Flow r k (k+4) (ExecScratch a) :=
    scratchStack le ((Flow.plain st).trans (Flow.push c (sub8Bound room.fst)))
  have rb : reg (stage r (k+4)) 3 = Roles.procAddr s := by
    rw [c.regs 3 (by decide), v.other 3 (by decide), u.other 3 (by decide), t.other 3 (by decide), bx]
  obtain ⟨l,code,res⟩ := cb (k+4) (sp-8) (reg (stage r k) 5) s c.dest c.ptr
    ⟨c.keep c.entry,c.top⟩ (flowSpace f room.rest)
    ((c.regs 7 (by decide)).trans (v.val.trans (by change reg (stage r (k+1+1)) 3 = _; rw [u.other 3 (by decide), t.other 3 (by decide), bx])))
    ((c.regs 6 (by decide)).trans ((v.other 6 (by decide)).trans ((u.other 6 (by decide)).trans t.val)))
    ((c.regs 2 (by decide)).trans ((v.other 2 (by decide)).trans (u.val.trans (by
      change reg (stage r (k+1)) 5 + (0x98#8).signExtend 64 = _
      rw [t.other 5 (by decide)]))))
  obtain ⟨fl,auth,fd,after⟩ := imageFacts res.flow (sub8_le room.fst le) (facts.scratch f)
  exact ⟨l, code, res.dest, res.rsp.trans (BitVec.sub_add_cancel sp 8),
    (res.callee 3 (by decide) (by decide)).trans rb, res.rax, (scratchWrites f).trans fl, after,
    (prior.after (scratchAuthority f) (scratchFds f)).after auth fd⟩

theorem execAbort (o : Ordinary r) (h : Reached r k root 0x201c3b)
    (ptr : reg (stage r k) 4 = sp) (le : sp.toNat ≤ a.toNat)
    (room : Space (r.state k).cpu.external sp (depth+1))
    (bx : reg (stage r k) 3 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (cb : ProcExitCb r root depth) (prior : Committed m (r.state k).cpu.external s) :
    ∃ l, Reached r l root 0x201c48 ∧ reg (stage r l) 4 = sp ∧
      Flow r k l (ExecWrites a) ∧ Committed m (r.state l).cpu.external s ∧
      (∀ j, fdOfile (r.state l).cpu.external s j = 0) := by
  have t := mov64RRStep o h 0x48 0xdf (by decide) rfl b201c3b
  have u := mov32Imm32Step o t.dest 0xbe (by unfold MovImmOpcode; decide) 9 b201c3e
  have st := t.still.trans u.still
  have c := call o u.dest (by rw [u.other 4 (by decide), t.other 4 (by decide), ptr])
    (room.fst.transport st.frame) 0xfffff328 b201c43 (by decide)
  have f : Flow r k (k+3) (ExecScratch a) :=
    scratchStack le ((Flow.plain st).trans (Flow.push c (sub8Bound room.fst)))
  have fs := facts.scratch f
  obtain ⟨l,res,zero⟩ := cb (k+3) (sp-8) s c.dest c.ptr ⟨c.keep c.entry,c.top⟩ (flowSpace f room.rest)
    ((c.regs 7 (by decide)).trans ((u.other 7 (by decide)).trans (t.val.trans bx)))
    ((c.regs 6 (by decide)).trans u.val) fs.live fs.valid fs.pipes
  obtain ⟨fl,auth,cf,none,closed⟩ := exitFacts res.flow (sub8_le room.fst le) fs.confined zero
  have mid := prior.after (scratchAuthority f) (scratchFds f)
  refine ⟨l,res.dest,res.rsp.trans (BitVec.sub_add_cancel sp 8),(scratchWrites f).trans fl,
    ⟨mid.same.trans auth, ⟨fun j _ => zero j, ?_⟩, none, cf⟩,zero⟩
  intro t ne j
  exact ⟨(closed.2 t ne j).1.trans (mid.closed.2 t ne j).1,
    (closed.2 t ne j).2.trans (mid.closed.2 t ne j).2⟩

theorem execCommit (o : Ordinary r) (h : Reached r k root 0x201c1e)
    (ptr : reg (stage r k) 4 = sp) (le : sp.toNat ≤ a.toNat)
    (room : Space (r.state k).cpu.external sp (depth+5)) (hd : 3 ≤ depth)
    (bx : reg (stage r k) 3 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (np : OfilePutNonPipe r root depth) (load : ImageCommitCb r root depth)
    (exitCb : ProcExitCb r root depth) :
    ∃ l, Reached r l root 0x201ace ∧ reg (stage r l) 4 = sp ∧ reg (stage r l) 15 = 0 ∧
      Flow r k l (ExecWrites a) ∧ Committed (r.state k).cpu.external (r.state l).cpu.external s := by
  obtain ⟨i,hi,pi,bi,_,fi,si,ci⟩ := execClosePass o h ptr le room hd bx facts np
  obtain ⟨j,code,hj,pj,bj,ax,fj,sj,cj⟩ := execInstall o hi pi le
    (flowSpace fi (room.limit (by omega))) bi si load ci
  obtain ⟨t,z,_⟩ := test64SelfStep o hj 0x48 0xc0 (by decide) rfl rfl b201c36
  change cc (stage r (j+1)) 4 = decide (reg (stage r j) 0 = 0) at z
  rw [ax] at z
  have b := cond8 o t.dest 4 0x0d _ z b201c39 (by decide)
  have st := t.still.trans b.still
  have fp := (fi.trans fj).trans (.plain st)
  have p := (b.regs 4).trans ((t.regs 4).trans pj)
  have next : ∃ u, Reached r u root 0x201c48 ∧ reg (stage r u) 4 = sp ∧
      Flow r k u (ExecWrites a) ∧ Committed (r.state k).cpu.external (r.state u).cpu.external s := by
    by_cases eq : code = 0
    · have dest := b.dest
      rw [decide_eq_true eq] at dest
      exact ⟨j+2, dest, p, fp, cj.still st⟩
    · have dest := b.dest
      rw [decide_eq_false eq] at dest
      obtain ⟨u,d,pu,fu,cu,_⟩ := execAbort o dest p le (flowSpace fp (room.limit (by omega)))
        ((b.regs 3).trans ((t.regs 3).trans bj)) (sj.scratch (.plain st : Flow r j (j+2) (ExecScratch a)))
        exitCb (cj.still st)
      exact ⟨u,d,pu,fp.trans fu,cu⟩
  obtain ⟨u,d,pu,fu,cu⟩ := next
  have clr := xor32SelfRexStep o d 0x45 0xff (by decide) rfl rfl b201c48
  have jump := jump32 o clr.dest 0xfffffe7e b201c4b (by decide)
  have tail := clr.still.trans jump.still
  exact ⟨u+2, jump.dest, (jump.regs 4).trans ((clr.other 4 (by decide)).trans pu),
    (jump.regs 15).trans clr.val, fu.trans (.plain tail), cu.still tail⟩

end Channel
end JobChannel.HTTPS.Agent.Low
