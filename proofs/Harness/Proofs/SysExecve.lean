import Harness.Proofs.ExecVecStart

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

def ResolveExecCb (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ (k : Nat) (sp bp base : Word) (s : Fin 16),
    Reached r k root 0x205010 → reg (stage r k) 4 = sp →
    Contains (r.state k).cpu.external sp 0x2019b0 → Space (r.state k).cpu.external sp depth →
    reg (stage r k) 7 = Roles.procAddr s → reg (stage r k) 5 = bp →
    reg (stage r k) 2 = bp + (0xcc#8).signExtend 64 →
    base = bp - 40 →
    ∃ l v, SyscallResult r k l root 0x2019b0 sp v (ExecScratch base)

def ExecCopyVecCb (r : KernelRun) (root : Word) (depth : Nat) (env : Bool) : Prop :=
  ∀ (k : Nat) (sp : Word) (s : Fin 16),
    Reached r k root (if env then 0x201ae8 else 0x2019bc) →
    reg (stage r k) 4 = execSP sp → reg (stage r k) 5 = sp - 8 →
    reg (stage r k) 3 = Roles.procAddr s →
    Space (r.state k).cpu.external (execSP sp) depth →
    ∃ l, Flow r k l (ExecScratch (execBase sp)) ∧ reg (stage r l) 4 = execSP sp ∧
      reg (stage r l) 5 = sp - 8 ∧ reg (stage r l) 3 = Roles.procAddr s ∧
      ((Reached r l root 0x201ace ∧ reg (stage r l) 15 ≠ 0) ∨
       Reached r l root (if env then 0x201bde else 0x201ae8))

def ExecVecInputs (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ {env : Bool} {k : Nat} {sp : Word} {s : Fin 16},
    Reached r k root (if env then 0x201ae8 else 0x2019bc) →
    reg (stage r k) 4 = execSP sp → reg (stage r k) 5 = sp - 8 →
    reg (stage r k) 3 = Roles.procAddr s →
    Space (r.state k).cpu.external (execSP sp) depth →
    ExecVec.Access r k root sp s (reg (stage r k) (if env then 13 else 12)) ∧
    (env = true → memLoad (r.state k).cpu.external (ExecVec.saved sp) 64 = reg (stage r k) 13 ∧
      (ExecVec.used r k).toNat ≤ 4096)

theorem execCopyVec_discharged (o : Ordinary r) (deep : 12 ≤ depth)
    (a : ExecVecInputs r root depth) (env : Bool) : ExecCopyVecCb r root depth env := by
  intro k sp s h ptr bp bx room
  obtain ⟨access,bounds⟩ := a (env := env) h ptr bp bx room
  have completed : ∃ l, ExecVec.Finished r k l root sp s env := by
    cases env
    · exact ExecVec.argv o h ptr bp bx (room.limit deep) access
    · exact ExecVec.envp o h ptr bp bx (room.limit deep) access (bounds rfl).1 (bounds rfl).2
  obtain ⟨l,z⟩ := completed
  exact ⟨l,z.flow,z.ptr,z.bp,z.bx,z.result⟩

def ElfValidateCb (r : KernelRun) (root : Word) (depth : Nat) : Prop :=
  ∀ (k : Nat) (sp : Word) (s : Fin 16),
    Reached r k root 0x201bde → reg (stage r k) 4 = execSP sp →
    reg (stage r k) 5 = sp - 8 → reg (stage r k) 3 = Roles.procAddr s →
    Space (r.state k).cpu.external (execSP sp) depth →
    ∃ l, Reached r l root 0x201c12 ∧ Flow r k l (ExecScratch (execBase sp)) ∧
      reg (stage r l) 4 = execSP sp ∧ reg (stage r l) 5 = sp - 8 ∧ reg (stage r l) 3 = Roles.procAddr s

structure ExecCallbacks (r : KernelRun) (root : Word) (depth : Nat) : Prop where
  resolve : ResolveExecCb r root depth
  argv : ExecCopyVecCb r root (depth+5) false
  envp : ExecCopyVecCb r root (depth+5) true
  validate : ElfValidateCb r root (depth+5)
  nonPipe : OfilePutNonPipe r root depth
  install : ImageCommitCb r root depth
  abort : ProcExitCb r root depth

private theorem checkExecReturn {pc : Word} (o : Ordinary r) (h : Reached r k root pc)
    (rel : BitVec 32)
    (mv : Slice pc [0x49,0x89,0xc7]) (test : Slice (pc+3) [0x48,0x85,0xc0])
    (br : Slice (pc+3+3) (0x0f :: jccOpcode32 5 :: immBytes 32 rel))
    (target : branchTarget (pc+3+3) 6 (rel.signExtend 64) = 0x201ace) :
    Still r k (k+3) ∧
    (∀ j, j ≠ 15 → reg (stage r (k+3)) j = reg (stage r k) j) ∧
    reg (stage r (k+3)) 15 = reg (stage r k) 0 ∧
    ((Reached r (k+3) root 0x201ace ∧ reg (stage r (k+3)) 15 ≠ 0) ∨
      (Reached r (k+3) root (pc+3+3+6) ∧ reg (stage r k) 0 = 0)) := by
  have m := mov64RRStep o h 0x49 0xc7 (by decide) rfl mv
  obtain ⟨t,z,_⟩ := test64SelfStep o m.dest 0x48 0xc0 (by decide) rfl rfl test
  have ne : cc (stage r (k+2)) 5 = !decide (reg (stage r k) 0 = 0) := by
    rw [cc, condHolds_5, ← condHolds_4, ← cc, z]
    change (!decide (reg (stage r (k+1)) 0 = 0)) = _
    rw [m.other 0 (by decide)]
  have b := cond32 o t.dest 5 rel _ ne br (by rw [target]; decide)
  have val : reg (stage r (k+3)) 15 = reg (stage r k) 0 :=
    (b.regs 15).trans ((t.regs 15).trans m.val)
  refine ⟨(m.still.trans t.still).trans b.still,
    fun j j15 => (b.regs j).trans ((t.regs j).trans (m.other j j15)), val, ?_⟩
  have d := b.dest
  rw [target] at d
  by_cases eq : reg (stage r k) 0 = 0
  · rw [decide_eq_true eq] at d; exact .inr ⟨d,eq⟩
  · rw [decide_eq_false eq] at d; exact .inl ⟨d,by rw [val]; exact eq⟩

structure ExecVec.UserVectors (r : KernelRun) (k : Nat) (root : Word) (s : Fin 16) : Prop where
  map : Direct.Mapped r k root
  args : ∀ i < 32, ExecVec.PointerRead r k root s (reg (stage r k) 2 + num (i*8))
  envs : ∀ i < 32, ExecVec.PointerRead r k root s (reg (stage r k) 1 + num (i*8))
  chars : ∀ v n, n ≤ 4096 → RamfsPath.CharPages (r.state k).cpu.external s v n

theorem ExecVec.Locals.ofSpace (room : Space m sp 16) : ExecVec.Locals m sp := by
  have slot := room.rest.rest.rest.rest.rest.rest.fst
  have word := room.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.fst
  have start := room.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.rest.fst
  constructor
  · unfold execSP execBase
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc] at start ⊢
    exact start
  · unfold ExecVec.target
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc] at word ⊢
    exact word
  · unfold ExecVec.saved
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc] at slot ⊢
    exact slot

private def VecEvidence (r : KernelRun) (k : Nat) (root sp : Word) (s : Fin 16) (depth : Nat) :=
  (ExecCopyVecCb r root depth false ∧ ExecCopyVecCb r root depth true) ∨
  (12 ≤ depth ∧ ExecVec.Access r k root sp s (reg (stage r k) 2) ∧
    ExecVec.Access r k root sp s (reg (stage r k) 1))

private theorem resolveExec (o : Ordinary r) (h : Reached r k root 0x20199e)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (le : (execSP sp).toNat ≤ (execBase sp).toNat)
    (room : Space (r.state k).cpu.external (execSP sp) (depth+5))
    (di : reg (stage r k) 7 = Roles.procAddr s) (cb : ResolveExecCb r root depth) :
    ∃ l, Flow r k l (ExecScratch (execBase sp)) ∧ reg (stage r l) 4 = execSP sp ∧
      reg (stage r l) 5 = sp - 8 ∧ reg (stage r l) 3 = Roles.procAddr s ∧
      reg (stage r l) 12 = reg (stage r k) 2 ∧ reg (stage r l) 13 = reg (stage r k) 1 ∧
      ((Reached r l root 0x201ace ∧ reg (stage r l) 15 ≠ 0) ∨ Reached r l root 0x2019bc) := by
  have t := mov64RRStep o h 0x49 0xcd (by decide) rfl b20199e
  have u := mov64RRStep o t.dest 0x49 0xd4 (by decide) rfl b2019a1
  have v := mov64RRStep o u.dest 0x48 0xfb (by decide) rfl b2019a4
  have w := lea64Step o v.dest 0x48 (by decide) 2 (.base 5 (.d8 0xcc)) (by decide) rfl rfl b2019a7
  have st := ((t.still.trans u.still).trans v.still).trans w.still
  have p : reg (stage r (k+4)) 4 = execSP sp := by
    rw [w.other 4 (by decide), v.other 4 (by decide), u.other 4 (by decide), t.other 4 (by decide), ptr]
  have c := call o w.dest (by rw [p]) (room.fst.transport st.frame) 0x3660 b2019ab (by decide)
  have f := scratchStack le ((Flow.plain st).trans (Flow.push c (sub8Bound room.fst)))
  have b5 : reg (stage r (k+3)) 5 = sp-8 := by
    rw [v.other 5 (by decide), u.other 5 (by decide), t.other 5 (by decide), bp]
  have rbp := (c.regs 5 (by decide)).trans ((w.other 5 (by decide)).trans b5)
  have rdi : reg (stage r (k+5)) 7 = Roles.procAddr s := by
    rw [c.regs 7 (by decide), w.other 7 (by decide), v.other 7 (by decide),
      u.other 7 (by decide), t.other 7 (by decide), di]
  have rbx : reg (stage r (k+5)) 3 = Roles.procAddr s :=
    (c.regs 3 (by decide)).trans ((w.other 3 (by decide)).trans (v.val.trans
      ((u.other 7 (by decide)).trans ((t.other 7 (by decide)).trans di))))
  obtain ⟨i,code,res⟩ := cb (k+5) (execSP sp-8) (sp-8) (execBase sp) s c.dest c.ptr
    ⟨c.keep c.entry,c.top⟩ (flowSpace f (room.rest.limit (by omega))) rdi rbp
    ((c.regs 2 (by decide)).trans (w.val.trans (by
      change reg (stage r (k+3)) 5 + (0xcc#8).signExtend 64 = _
      rw [b5])))
    (by unfold execBase; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl)
  obtain ⟨tail,keep,_,branch⟩ := checkExecReturn o res.dest 0x112 b2019b0 b2019b3 b2019b6 (by decide)
  refine ⟨i+3, (f.trans res.flow).trans (.plain tail),
    (keep 4 (by decide)).trans (res.rsp.trans (BitVec.sub_add_cancel _ _)),
    (keep 5 (by decide)).trans ((res.callee 5 (by decide) (by decide)).trans rbp),
    (keep 3 (by decide)).trans ((res.callee 3 (by decide) (by decide)).trans rbx), ?_, ?_, ?_⟩
  · rw [keep 12 (by decide),res.callee 12 (by decide) (by decide),c.regs 12 (by decide),
      w.other 12 (by decide),v.other 12 (by decide)]
    exact u.val.trans (t.other 2 (by decide))
  · rw [keep 13 (by decide),res.callee 13 (by decide) (by decide),c.regs 13 (by decide),
      w.other 13 (by decide),v.other 13 (by decide),u.other 13 (by decide)]
    exact t.val
  · exact branch.imp_right fun e => e.1

private theorem execPrepareCore (o : Ordinary r) (h : Reached r k root 0x20199e)
    (ptr : reg (stage r k) 4 = execSP sp) (bp : reg (stage r k) 5 = sp - 8)
    (le : (execSP sp).toNat ≤ (execBase sp).toNat)
    (room : Space (r.state k).cpu.external (execSP sp) (depth+5))
    (di : reg (stage r k) 7 = Roles.procAddr s) (resolve : ResolveExecCb r root depth)
    (v : VecEvidence r k root sp s (depth+5)) (validate : ElfValidateCb r root (depth+5)) :
    ∃ l, Flow r k l (ExecScratch (execBase sp)) ∧ reg (stage r l) 4 = execSP sp ∧
      reg (stage r l) 3 = Roles.procAddr s ∧
      ((Reached r l root 0x201ace ∧ reg (stage r l) 15 ≠ 0) ∨ Reached r l root 0x201c1e) := by
  obtain ⟨i,f,p,b,x,r12,r13,e|h1⟩ := resolveExec o h ptr bp le room di resolve
  · exact ⟨i,f,p,x,.inl e⟩
  have vectors : ∃ n, Flow r i n (ExecScratch (execBase sp)) ∧ reg (stage r n) 4 = execSP sp ∧
      reg (stage r n) 5 = sp-8 ∧ reg (stage r n) 3 = Roles.procAddr s ∧
      ExecVec.Exit r n root true := by
    rcases v with ⟨argv,envp⟩|⟨deep,args,envs⟩
    · obtain ⟨j,g,q,c,y,e|h2⟩ := argv i sp s h1 p b x (flowSpace f room)
      · exact ⟨j,g,q,c,y,.inl e⟩
      obtain ⟨n,u,t,d,z,done⟩ := envp j sp s h2 q c y (flowSpace (f.trans g) room)
      exact ⟨n,g.trans u,t,d,z,done⟩
    have bounds : ∀ u, ExecScratch (execBase sp) u → 0x20d210 ≤ u.toNat ∧ u.toNat < 0x1600000 := by
      have lim := args.words.layout.2.2
      have hi := args.words.slot.hi
      unfold ExecScratch StackPart
      intros
      omega
    obtain ⟨n,dn⟩ := ExecVec.pair o h1 p b x (flowSpace f (room.limit deep))
      (by rw [r12]; exact args.transport f bounds) (by rw [r13]; exact envs.transport f bounds)
    exact ⟨n,dn.flow,dn.ptr,dn.bp,dn.bx,dn.result⟩
  obtain ⟨n,u,t,d,z,e|h3⟩ := vectors
  · exact ⟨n,f.trans u,t,z,.inl e⟩
  have fu := f.trans u
  obtain ⟨v,h4,fv,pv,_,bv⟩ := validate n sp s h3 t d z (flowSpace fu room)
  obtain ⟨tail,keep,_,branch⟩ := checkExecReturn o h4 0xfffffeb0 b201c12 b201c15 b201c18 (by decide)
  exact ⟨v+3,(fu.trans fv).trans (.plain tail),(keep 4 (by decide)).trans pv,
    (keep 3 (by decide)).trans bv,branch.imp_right fun e => e.1⟩

def ExecOutcome (m m' : Ram) (s : Fin 16) (v : Word) : Prop :=
  (v ≠ 0 ∧ SameAuthority m m' ∧ SameFds m m') ∨ (v = 0 ∧ Committed m m' s)

theorem ExecOutcome.authority {v : Word} (h : ExecOutcome m m' s v) : SameAuthority m m' :=
  h.elim (fun e => e.2.1) (fun e => e.2.same)

theorem ExecOutcome.confined {v : Word} (h : ExecOutcome m m' s v) (c : ConfinedFds m) : ConfinedFds m' :=
  h.elim (fun e => e.2.2.preserve c) (fun e => e.2.confined)

private theorem sysExecveCore (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 3 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (resolve : ResolveExecCb r root depth) (v : VecEvidence r k root sp s (depth+5))
    (validate : ElfValidateCb r root (depth+5)) (nonPipe : OfilePutNonPipe r root depth)
    (install : ImageCommitCb r root depth) (abort : ProcExitCb r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (r.state k).cpu.external (r.state l).cpu.external s v := by
  by_cases deny : canFs (r.state k).cpu.external s = 0
  · have res := sys_execve_eacces o h ptr top (room.limit (by omega)) low di facts.live deny
    refine ⟨k+20,0xfffffffffffffff3,
      ⟨res.dest,res.rsp,res.rax,res.callee,res.flow.allow fun _ => Or.inl⟩,
      .inl ⟨by decide,sameAuthority_stack res.flow,?_⟩⟩
    exact fun t j => fdReadPreserved_stack res.flow t j
  obtain ⟨d,fl,p,bp,keep,bound,free,saved⟩ := execEnter (depth := depth+5) o h ptr top room
  have rdi := (keep 7 (by decide) (by decide)).trans di
  obtain ⟨b,t⟩ := sys_execve_gate o d rdi (facts.live.flow fl)
  have perm : canFs (r.state (k+8)).cpu.external s ≠ 0 := by
    rw [(sameAuthority_stack fl s).2.1]; exact deny
  rw [ite_eq_right perm] at b
  have st := t.still.trans b.still
  have lo := saved.first.lo
  have le : (execSP sp).toNat ≤ (execBase sp).toNat := by
    unfold execSP
    rw [BitVec.toNat_sub, show (72 : Word).toNat = 72 from rfl]
    omega
  have src : VecEvidence r (k+8+2) root sp s (depth+5) := by
    rcases v with old | ⟨deep,args,envs⟩
    · exact .inl old
    have bounds : ∀ u, StackPart sp u → 0x20d210 ≤ u.toNat ∧ u.toNat < 0x1600000 := by
      have hi := top.hi
      unfold StackPart
      intros
      omega
    have enter := fl.trans (.plain st)
    refine .inr ⟨deep,?_,?_⟩
    · rw [b.regs,t.regs,keep 2 (by decide) (by decide)]
      exact args.transport enter bounds
    · rw [b.regs,t.regs,keep 1 (by decide) (by decide)]
      exact envs.transport enter bounds
  obtain ⟨i,prep,pi,bi,stageResult⟩ := execPrepareCore o b.dest
    ((b.regs 4).trans ((t.regs 4).trans p)) ((b.regs 5).trans ((t.regs 5).trans bp)) le
    (flowSpace (P := fun _ => False) (.plain st) free) ((b.regs 7).trans ((t.regs 7).trans rdi))
    resolve src validate
  have total := (Flow.plain st).trans prep
  have widened : Flow r k i (ExecScratch sp) :=
    (scratchStack (Nat.le_refl _) fl).trans (total.allow fun _ e =>
      e.elim (fun hs => .inl ⟨hs.1,Nat.lt_of_lt_of_le hs.2 bound⟩) Or.inr)
  have ready : ∃ j, Reached r j root 0x201ace ∧ reg (stage r j) 4 = execSP sp ∧
      Flow r (k+8) j (ExecWrites (execBase sp)) ∧
      ExecOutcome (r.state k).cpu.external (r.state j).cpu.external s (reg (stage r j) 15) := by
    rcases stageResult with ⟨err,ne⟩ | ok
    · exact ⟨i,err,pi,scratchWrites total,.inl ⟨ne,scratchAuthority widened,scratchFds widened⟩⟩
    obtain ⟨j,dj,pj,zj,fj,cj⟩ := execCommit o ok pi le (flowSpace total free) hd bi
      (facts.scratch widened) nonPipe install abort
    exact ⟨j,dj,pj,(scratchWrites total).trans fj,
      .inr ⟨zj,cj.before (scratchAuthority widened) (scratchFds widened)⟩⟩
  obtain ⟨j,dj,pj,body,result⟩ := ready
  obtain ⟨done,rsp,ax,regs,tail⟩ := execLeave o dj pj (saved.above (execAbove body lo)) low
  have f : Flow r k j (ExecWrites sp) :=
    (fl.allow fun _ => Or.inl).trans (body.allow fun _ e =>
      e.elim (fun hs => .inl ⟨hs.1,Nat.lt_of_lt_of_le hs.2 bound⟩) Or.inr)
  refine ⟨j+9,_,⟨done,rsp,ax,regs,f.trans (.plain tail)⟩,?_⟩
  rcases result with ⟨ne,auth,old⟩ | ⟨z,commit⟩
  · have early : SameAuthority (r.state j).cpu.external (r.state (j+9)).cpu.external :=
      sameAuthority_of_flow (P := fun _ => False) (.plain tail) (by intros; exact id)
    have fd : SameFds (r.state j).cpu.external (r.state (j+9)).cpu.external :=
      fun t u => fdReadPreserved_still tail t u
    exact .inl ⟨ne,auth.trans early,fun t u =>
      ⟨(fd t u).1.trans (old t u).1,(fd t u).2.trans (old t u).2⟩⟩
  · exact .inr ⟨z,commit.still tail⟩

theorem sys_execve (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 3 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (cb : ExecCallbacks r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (r.state k).cpu.external (r.state l).cpu.external s v := by
  exact sysExecveCore o h ptr top room hd low di facts cb.resolve (.inl ⟨cb.argv,cb.envp⟩)
    cb.validate cb.nonPipe cb.install cb.abort

theorem sys_execve_from_memory (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 7 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (users : ExecVec.UserVectors r k root s) (resolve : ResolveExecCb r root depth)
    (validate : ElfValidateCb r root (depth+5)) (nonPipe : OfilePutNonPipe r root depth)
    (install : ImageCommitCb r root depth) (abort : ProcExitCb r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (r.state k).cpu.external (r.state l).cpu.external s v := by
  have locals := ExecVec.Locals.ofSpace (room.limit (by omega))
  exact sysExecveCore o h ptr top room (by omega) low di facts resolve
    (.inr ⟨by omega,⟨locals,facts.live,users.map,users.args,users.chars⟩,
      ⟨locals,facts.live,users.map,users.envs,users.chars⟩⟩)
    validate nonPipe install abort

theorem sys_execve_discharged (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 7 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (resolve : ResolveExecCb r root depth) (vectors : ExecVecInputs r root (depth+5))
    (validate : ElfValidateCb r root (depth+5)) (nonPipe : OfilePutNonPipe r root depth)
    (install : ImageCommitCb r root depth) (abort : ProcExitCb r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ExecOutcome (r.state k).cpu.external (r.state l).cpu.external s v := by
  have copies := execCopyVec_discharged o (by omega : 12 ≤ depth+5) vectors
  exact sys_execve o h ptr top room (by omega) low di facts
    ⟨resolve,copies false,copies true,validate,nonPipe,install,abort⟩

theorem sysExecve_preserves_confinedFds (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 3 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (cb : ExecCallbacks r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      ConfinedFds (r.state l).cpu.external := by
  obtain ⟨l,v,res,outcome⟩ := sys_execve o h ptr top room hd low di facts cb
  exact ⟨l,v,res,outcome.confined facts.confined⟩

theorem sysExecve_preserves_authority (o : Ordinary r) (h : Reached r k root 0x201980)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp (depth+20)) (hd : 3 ≤ depth) (low : ret.toNat < 2^32)
    (di : reg (stage r k) 7 = Roles.procAddr s) (facts : ExecFacts (r.state k).cpu.external s)
    (cb : ExecCallbacks r root depth) :
    ∃ l v, SyscallResult r k l root ret sp v (ExecWrites sp) ∧
      SameAuthority (r.state k).cpu.external (r.state l).cpu.external := by
  obtain ⟨l,v,res,outcome⟩ := sys_execve o h ptr top room hd low di facts cb
  exact ⟨l,v,res,outcome.authority⟩

end Channel
end JobChannel.HTTPS.Agent.Low
