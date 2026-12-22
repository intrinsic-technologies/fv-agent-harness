import Harness.Proofs.ElfLoad
import Harness.Proofs.ElfCopy
import Harness.Proofs.CopyFault
import Harness.Proofs.ImageTables

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.ElfExec
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Sched (R D M field area Trail Slot)
open _root_.JobChannel.HTTPS.Agent.Low.Channel
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add)

variable {root ret sp p q a x w : Word} {r : KernelRun} {k l u n : Nat} {s : Slot}

open _root_.JobChannel.HTTPS.Agent.Low.Direct (virtualAt stackBelow)
open Transfer (userByte homeOf userAt)
open Startup.Window (Span Present)
variable {m m' : Ram} {src dst buf hub off info : Word} {i j t depth : Nat}
variable {A B : Nat → Prop} {P : Word → Prop}

variable {f : Body .commit} {file : FileData} {z : Prop}

def NestedLoad (f : Body .commit) (depth : Nat) (file : FileData) (k : Nat) :=
  Space (M f.r k) (R f.r k 4) 6 ∧
  LoadAccess (loadFrame f.r k f.root f.c.who) depth file

theorem loadRun (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root) (a : Invocation f k 0x2062b0 ret)
    (args : NestedLoad f depth file k) : BackTo f k ret := by
  obtain ⟨l,v⟩ := elf_load o cb maps ⟨a.dest,.start args.1 a.top,a.low⟩ args.2
  exact ⟨l,v.dest,v.ptr,v.keep,v.trail.widen fun _ hit =>
    Or.inl (Or.imp_left (fun st => ⟨st.1,Nat.lt_of_lt_of_le st.2 a.le⟩) hit)⟩

def UserArgs (f : Body .commit) (k : Nat) :=
  Space (M f.r k) (R f.r k 4) 11 ∧ R f.r k 7 = Roles.procAddr f.c.who ∧
  (R f.r k 1 = 0 ∨ ∃ n, R f.r k 1 = num n ∧ 0 < n ∧ n ≤ Harness.chunkMax ∧
    (Transfer.InvalidUserSpan (M f.r k) f.c.who (R f.r k 6) n true ∨
      (∃ live, Transfer.CopyContext f.r k f.root f.c.who live (R f.r k 6) n ∧
        LocalBuffer (M f.r k) (R f.r k 2) n)))

theorem userRun (o : Ordinary f.r) (a : Invocation f k 0x205b90 ret)
    (args : UserArgs f k) : BackTo f k ret := by
  obtain ⟨room,di,mode⟩ := args
  have stk (x : Word) (st : StackPart (R f.r k 4) x) : Phase.commit.mask f.c x.toNat :=
    .inl (.inl ⟨st.1,Nat.lt_of_lt_of_le st.2 a.le⟩)
  rcases mode with zero|⟨n,cx,pos,cap,bad|⟨live,ctx,src⟩⟩
  · obtain ⟨v,_,fl⟩ := copyToZero o (a.atCall di rfl rfl zero) a.low room
    exact ⟨_,v.dest,v.ptr,v.keep,trailOfFlow fl stk⟩
  · obtain ⟨v,_,fl⟩ := Transfer.copyToUserFault o (a.atCall di rfl rfl cx) a.low room pos cap bad
    exact ⟨_,v.dest,v.ptr,v.keep,trailOfFlow fl stk⟩
  · obtain ⟨v,mv⟩ := copyToUser o (a.atCall di rfl rfl cx) a.low room ctx pos cap src
    refine ⟨_,v.dest,v.ptr,v.saved,trailOfFlow mv.flow ?_⟩
    rintro x (st|⟨i,lt,rfl⟩)
    · exact stk x st
    · exact .inl (.inr (.inr (byteInSlot _ ctx.span lt)))

def ResetArgs (f : Body .commit) (k : Nat) :=
  R f.r k 3 = Roles.procAddr f.c.who ∧ Space (M f.r k) (R f.r k 4) 3 ∧
  Backed (M f.r k) (R f.r k 15) 8 ∧ Backed (M f.r k) (R f.r k 5-48) 8 ∧
  (R f.r k 4).toNat ≤ f.c.sp.toNat

structure CommitAccess (f : Body .commit) (depth : Nat) (file : FileData) : Prop where
  reset : ∀ {j}, Point f j 0x2017b4 → ResetArgs f j
  at2016f8 : Guard f op2016f8
  args2016f8 : Calls f 0x2062b0 0x2016fd (NestedLoad f depth file)
  at201709 : Guard f op201709
  at20171d : Guard f op20171d
  args20171d : Calls f 0x2053e0 0x201722 (PageArgs f)
  at201735 : Guard f op201735
  at201752 : Guard f op201752
  args201752 : Calls f 0x2053e0 0x201757 (PageArgs f)
  at201768 : Guard f op201768
  at201792 : Guard f op201792
  args201792 : Calls f 0x205b90 0x201797 (UserArgs f)
  at2017aa : Guard f op2017aa
  at20185a : Guard f op20185a
  at20185e : Guard f op20185e
  at201865 : Guard f op201865
  at201881 : Guard f op201881
  at201887 : Guard f op201887
  at20188f : Guard f op20188f
  at2018b0 : Guard f op2018b0
  at2018ba : Guard f op2018ba
  at2018d6 : Guard f op2018d6
  at2018f2 : Guard f op2018f2
  at2018fd : Guard f op2018fd
  at201915 : Guard f op201915
  at201924 : Guard f op201924
  at201933 : Guard f op201933
  at201952 : Guard f op201952
  at201959 : Guard f op201959
  args201959 : Calls f 0x205b90 0x20195e (UserArgs f)

theorem resetRun (reset : ProcResetCb f.r f.root) (a : Point f k 0x2017b4)
    (g : ResetArgs f k) : ∃ l, Point f l 0x20185a := by
  obtain ⟨di,room,info,slot,le⟩ := g
  obtain ⟨l,d,ptr,_,_,tr,_,_⟩ := reset.run a.dest rfl rfl di rfl room info slot
  refine ⟨l,d,a.trail.trans (tr.widen ?_),ptr.trans a.ptr, (by intro eq; cases eq),by intro eq; cases eq⟩
  rintro y (st|hit)
  · exact .inl (.inl ⟨st.1,Nat.lt_of_lt_of_le st.2 le⟩)
  · exact .inr (.inl hit)

theorem advance201757 (o : Ordinary r) (h : Reached r k root 0x201757) :
    R r (k+1) 13 = R r k 13 + 4096 := by
    letI := binding r k
    letI : MemoryLayout Uart.Bus := layout
    letI := fetch root
    letI := data root
    obtain ⟨_,edge,e⟩ := plain h 0x20175e
      (add_r64_imm32_effect_step 0x201757 0x49 0xc5 0x1000 (by decide) rfl rfl)
      (add_r64_imm32_effect_exact 0x201757 0x49 0xc5 0x1000 (by decide) rfl rfl)
      h.pc b201757 rfl rfl
    exact (Fetched.regs edge o 13).trans e.writes

theorem stackPages (o : Ordinary f.r) (maps : UserMapPageCb f.r f.root)
    (g : CommitAccess f depth file)
    (go201763 : From f 0x201763 z) (go201768 : From f 0x201768 z) : From f 0x201740 z := by
  refine countLoop (d := 13) (z := z) (p := 0x201740) ?_
  intro first start back
  let index := R f.r first 13
  have go201740 : Counted f 0x201740 13 index z := by
    intro j h tag
    have v := h.step o op201740 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+1) 0x201747 := v.1
    have tag := (v.2 13 (by decide)).trans tag
    have v := h.step o op201747 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+2) 0x20174a := v.1
    have tag := (v.2 13 (by decide)).trans tag
    have v := h.step o op20174a rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+3) (if cc (stage f.r (j+2)) 7 then 0x201768 else 0x20174c) := v.1
    have tag := (v.2 13 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact go201768 hit
    have v := h.step o op20174c rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+4) 0x20174f := v.1
    have tag := (v.2 13 (by decide)).trans tag
    have arg : R f.r (j+5) 6 = index :=
      (show Changed f.r (j+4) f.root 0x201752 6 (R f.r (j+4) 13) from
        mov64RRStep o h.dest 0x4c 0xee (by decide) rfl b20174f).val.trans tag
    have v := h.step o op20174f rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+5) 0x201752 := v.1
    have tag := (v.2 13 (by decide)).trans tag
    have e : Pushed f.r (j+5) f.root 0x2053e0 (R f.r (j+5) 4-8) 0x201757 :=
      call o h.dest rfl (g.at201752 h).1 0x3c89 b201752 (by decide)
    have atCall := h.invocation e (g.at201752 h).2 (by decide)
    have bound : pageVA index :=
      ((show R f.r (j+5+1) 6 = index from (e.regs 6 (by decide)).trans arg) ▸
        (g.args201752 atCall).2.2)
    unfold pageVA userSpan at bound
    obtain ⟨j201752,h,keep⟩ := h.invoke e (g.at201752 h).2 (by decide)
      fun a => pageRun maps a (g.args201752 a)
    have tag := (keep 13 (by decide) (by decide)).trans tag
    have value := advance201757 o h.dest
    have tag : R f.r (j201752+1) 13 = index+4096 :=
      value.trans (congrArg (·+4096) tag)
    have h : Point f (j201752+1) 0x20175e :=
      (h.step o op201757 rfl trivial (by decide) (by intro eq; cases eq)).1
    have v := h.step o op20175e rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j201752+1+1) 0x201761 := v.1
    have tag := (v.2 13 (by decide)).trans tag
    have v := h.step o op201761 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j201752+1+2) (if cc (stage f.r (j201752+1+1)) 4 then 0x201740 else 0x201763) := v.1
    have tag := (v.2 13 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact back hit (counterAdvance tag (by decide) (by change index.toNat + 4096 < _; omega))
    exact go201763 h
  exact go201740 start rfl

theorem argvLoop (o : Ordinary f.r) (g : CommitAccess f depth file)
    (go2018ca : From f 0x2018ca z) : From f 0x2018b0 z := by
  refine countLoop (d := 6) (z := z) (p := 0x2018b0) ?_
  intro first start back
  let index := R f.r first 6
  have go2018b0 : Counted f 0x2018b0 6 index z := by
    intro j h tag
    have v := h.step o op2018b0 rfl (g.at2018b0 h) (by decide) (by intro eq; cases eq)
    have h : Point f (j+1) 0x2018b7 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2018b7 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+2) 0x2018ba := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have bound : index.toNat < 256 := by
      rw [←tag]
      exact (g.at2018ba h).2.2
    have v := h.step o op2018ba rfl (g.at2018ba h) (by decide) (by intro eq; cases eq)
    have h : Point f (j+3) 0x2018c1 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have value : R f.r (j+4) 6 = R f.r (j+3) 6 + 8 :=
      (show Changed f.r (j+3) f.root 0x2018c5 6 (R f.r (j+3) 6 + 8) from
        Trap.add64Imm8Step o h.dest 0x48 0xc6 8 (by decide) rfl rfl b2018c1).val
    have tag : R f.r (j+3+1) 6 = index+8 :=
      value.trans (congrArg (·+8) tag)
    have h : Point f (j+3+1) 0x2018c5 :=
      (h.step o op2018c1 rfl trivial (by decide) (by intro eq; cases eq)).1
    have v := h.step o op2018c5 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+3+1+1) 0x2018c8 := v.1
    have tag := (v.2 6 (by decide)).trans tag
    have v := h.step o op2018c8 rfl trivial (by decide) (by intro eq; cases eq)
    have h : Point f (j+3+1+2) (if cc (stage f.r (j+3+1+1)) 5 then 0x2018b0 else 0x2018ca) := v.1
    have tag := (v.2 6 (by decide)).trans tag
    rcases pointCases h with hit | h
    · exact back hit (counterAdvance tag (by decide) (by change index.toNat + 8 < _; omega))
    exact go2018ca h
  exact go2018b0 start rfl

theorem advance2018f0 (o : Ordinary r) (h : Reached r k root 0x2018f0)
    (hi : (R r k 1).toNat < 40) : (R r k 1).toNat < (R r (k+1) 1).toNat := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,edge,e⟩ := plain h 0x2018f2
    (inc_r32_effect_step 0x2018f0 0xc1 rfl rfl)
    (inc_r32_effect_exact 0x2018f0 0xc1 rfl rfl)
    h.pc b2018f0 rfl rfl
  have eq : R r (k+1) 1 = ((R r k 1).setWidth 32 + 1).setWidth 64 :=
    (Fetched.regs edge o 1).trans e.writes
  rw [eq,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_setWidth,
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem envLoop (o : Ordinary f.r) (g : CommitAccess f depth file)
    (go20190d : From f 0x20190d z) : From f 0x2018f0 z := by
  intro entry h
  have first : Point f (entry+1) 0x2018f2 :=
    (h.step o op2018f0 rfl trivial (by decide) (by intro eq; cases eq)).1
  refine countLoop (d := 1) (z := z) (p := 0x2018f2) ?_ first
  intro j h back
  have a := h.step o op2018f2 rfl (g.at2018f2 h) (by decide) (by intro eq; cases eq)
  have h : Point f (j+1) 0x2018fa := a.1
  have b := h.step o op2018fa rfl trivial (by decide) (by intro eq; cases eq)
  have h : Point f (j+2) 0x2018fd := b.1
  have bound : (R f.r (j+2) 1).toNat < 40 := (g.at2018fd h).2.2
  have c := h.step o op2018fd rfl (g.at2018fd h) (by decide) (by intro eq; cases eq)
  have h : Point f (j+3) 0x201905 := c.1
  have d := h.step o op201905 rfl trivial (by decide) (by intro eq; cases eq)
  have h : Point f (j+4) 0x201908 := d.1
  have e := h.step o op201908 rfl trivial (by decide) (by intro eq; cases eq)
  have h : Point f (j+5) 0x20190b := e.1
  have v := h.step o op20190b rfl trivial (by decide) (by intro eq; cases eq)
  have h : Point f (j+6) (if cc (stage f.r (j+5)) 5 then 0x2018f0 else 0x20190d) := v.1
  rcases pointCases h with hit | done
  · have eq : R f.r (j+6) 1 = R f.r (j+2) 1 :=
      (v.2 1 (by decide)).trans ((e.2 1 (by decide)).trans
        ((d.2 1 (by decide)).trans (c.2 1 (by decide))))
    have val : R f.r (j+2) 1 = R f.r j 1 := (b.2 1 (by decide)).trans (a.2 1 (by decide))
    have lt := advance2018f0 o hit.dest (by rw [eq]; exact bound)
    rw [eq,val] at lt
    exact back (hit.step o op2018f0 rfl trivial (by decide) (by intro eq; cases eq)).1 lt
  exact go20190d done

theorem commitBody_with (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root)
    (reset : ∀ {k}, Point f k 0x2017b4 → ResetArgs f k → ∃ l, Point f l 0x20185a)
    (g : CommitAccess f depth file) (go201872 : From f 0x201872 z) : From f 0x2016ef z := by
  have go20186f : From f 0x20186f z := by
    intro j h
    have h : Point f (j+1) 0x201872 :=
      (h.step o op20186f rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go201872 h
  have go20185a : From f 0x20185a z := by
    intro j h
    have h : Point f (j+1) 0x20185e :=
      (h.step o op20185a rfl (g.at20185a h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x201865 :=
      (h.step o op20185e rfl (g.at20185e h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x20186c :=
      (h.step o op201865 rfl (g.at201865 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+4) 0x20186f :=
      (h.step o op20186c rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go20186f h
  have go2017a7 : From f 0x2017a7 z := by
    intro j h
    have h : Point f (j+1) 0x2017aa :=
      (h.step o op2017a7 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x2017ae :=
      (h.step o op2017aa rfl (g.at2017aa h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) (if cc (stage f.r (j+2)) 5 then 0x20186f else 0x2017b4) :=
      (h.step o op2017ae rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go20186f hit
    obtain ⟨_,next⟩ := reset h (g.reset h)
    exact go20185a next
  have go20190d : From f 0x20190d z := by
    intro j h
    have h : Point f (j+1) 0x201910 :=
      (h.step o op20190d rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x201913 :=
      (h.step o op201910 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x201915 :=
      (h.step o op201913 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+4) 0x201921 :=
      (h.step o op201915 rfl (g.at201915 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+5) 0x201924 :=
      (h.step o op201921 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+6) 0x201930 :=
      (h.step o op201924 rfl (g.at201924 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+7) 0x201933 :=
      (h.step o op201930 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+8) 0x20193f :=
      (h.step o op201933 rfl (g.at201933 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+9) 0x201943 :=
      (h.step o op20193f rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+10) 0x201946 :=
      (h.step o op201943 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+11) 0x20194a :=
      (h.step o op201946 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+12) 0x20194f :=
      (h.step o op20194a rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+13) 0x201952 :=
      (h.step o op20194f rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+14) 0x201956 :=
      (h.step o op201952 rfl (g.at201952 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+15) 0x201959 :=
      (h.step o op201956 rfl trivial (by decide) (by intro eq; cases eq)).1
    have e : Pushed f.r (j+15) f.root 0x205b90 (R f.r (j+15) 4-8) 0x20195e :=
      call o h.dest rfl (g.at201959 h).1 0x4232 b201959 (by decide)
    obtain ⟨j201959,h,_⟩ := h.invoke e (g.at201959 h).2 (by decide)
      fun a => userRun o a (g.args201959 a)
    have h : Point f (j201959+1) 0x201961 :=
      (h.step o op20195e rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j201959+2) 0x201968 :=
      (h.step o op201961 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j201959+3) 0x20196c :=
      (h.step o op201968 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j201959+4) 0x2017a7 :=
      (h.step o op20196c rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2017a7 h
  have go2018f0 : From f 0x2018f0 z := envLoop o g go20190d
  have go2018d4 : From f 0x2018d4 z := by
    intro j h
    have h : Point f (j+1) 0x2018d6 :=
      (h.step o op2018d4 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x2018e2 :=
      (h.step o op2018d6 rfl (g.at2018d6 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x2018e4 :=
      (h.step o op2018e2 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+4) (if cc (stage f.r (j+3)) 3 then 0x20190d else 0x2018e6) :=
      (h.step o op2018e4 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go20190d hit
    have h : Point f (j+5) 0x2018e8 :=
      (h.step o op2018e6 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+6) 0x2018f0 :=
      (h.step o op2018e8 rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2018f0 h
  have go2018cf : From f 0x2018cf z := by
    intro j h
    have h : Point f (j+1) 0x2018d4 :=
      (h.step o op2018cf rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2018d4 h
  have go2018ca : From f 0x2018ca z := by
    intro j h
    have h : Point f (j+1) 0x2018cd :=
      (h.step o op2018ca rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x2018d4 :=
      (h.step o op2018cd rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2018d4 h
  have go2018b0 : From f 0x2018b0 z := argvLoop o g go2018ca
  have go201881 : From f 0x201881 z := by
    intro j h
    have h : Point f (j+1) 0x201887 :=
      (h.step o op201881 rfl (g.at201881 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x20188d :=
      (h.step o op201887 rfl (g.at201887 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x20188f :=
      (h.step o op20188d rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+4) 0x201896 :=
      (h.step o op20188f rfl (g.at20188f h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+5) 0x201899 :=
      (h.step o op201896 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+6) (if cc (stage f.r (j+5)) 4 then 0x2018cf else 0x20189b) :=
      (h.step o op201899 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go2018cf hit
    have h : Point f (j+7) 0x2018a3 :=
      (h.step o op20189b rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+8) 0x2018a5 :=
      (h.step o op2018a3 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+9) 0x2018b0 :=
      (h.step o op2018a5 rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2018b0 h
  have go201768 : From f 0x201768 z := by
    intro j h
    have h : Point f (j+1) 0x20176f :=
      (h.step o op201768 rfl (g.at201768 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x201779 :=
      (h.step o op20176f rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x20177c :=
      (h.step o op201779 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+4) 0x201783 :=
      (h.step o op20177c rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+5) 0x201787 :=
      (h.step o op201783 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+6) 0x20178c :=
      (h.step o op201787 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+7) 0x20178f :=
      (h.step o op20178c rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+8) 0x201792 :=
      (h.step o op20178f rfl trivial (by decide) (by intro eq; cases eq)).1
    have e : Pushed f.r (j+8) f.root 0x205b90 (R f.r (j+8) 4-8) 0x201797 :=
      call o h.dest rfl (g.at201792 h).1 0x43f9 b201792 (by decide)
    obtain ⟨j201792,h,_⟩ := h.invoke e (g.at201792 h).2 (by decide)
      fun a => userRun o a (g.args201792 a)
    have h : Point f (j201792+1) 0x20179a :=
      (h.step o op201797 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j201792+2) (if cc (stage f.r (j201792+1)) 4 then 0x201881 else 0x2017a0) :=
      (h.step o op20179a rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go201881 hit
    have h : Point f (j201792+3) 0x2017a7 :=
      (h.step o op2017a0 rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go2017a7 h
  have go201763 : From f 0x201763 z := by
    intro j h
    have h : Point f (j+1) 0x201766 :=
      (h.step o op201763 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) (if cc (stage f.r (j+1)) 6 then 0x2017a7 else 0x201768) :=
      (h.step o op201766 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go2017a7 hit
    exact go201768 h
  have go201740 : From f 0x201740 z := stackPages o maps g go201763 go201768
  have go2016ef : From f 0x2016ef z := by
    intro j h
    have h : Point f (j+1) 0x2016f2 :=
      (h.step o op2016ef rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+2) 0x2016f5 :=
      (h.step o op2016f2 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j+3) 0x2016f8 :=
      (h.step o op2016f5 rfl trivial (by decide) (by intro eq; cases eq)).1
    have e : Pushed f.r (j+3) f.root 0x2062b0 (R f.r (j+3) 4-8) 0x2016fd :=
      call o h.dest rfl (g.at2016f8 h).1 0x4bb3 b2016f8 (by decide)
    obtain ⟨j2016f8,h,_⟩ := h.invoke e (g.at2016f8 h).2 (by decide)
      fun a => loadRun o cb maps a (g.args2016f8 a)
    have h : Point f (j2016f8+1) 0x201700 :=
      (h.step o op2016fd rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j2016f8+2) 0x201703 :=
      (h.step o op201700 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j2016f8+3) (if cc (stage f.r (j2016f8+2)) 5 then 0x20186f else 0x201709) :=
      (h.step o op201703 rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go20186f hit
    have h : Point f (j2016f8+4) 0x20170d :=
      (h.step o op201709 rfl (g.at201709 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j2016f8+5) 0x201717 :=
      (h.step o op20170d rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j2016f8+6) 0x20171a :=
      (h.step o op201717 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j2016f8+7) 0x20171d :=
      (h.step o op20171a rfl trivial (by decide) (by intro eq; cases eq)).1
    have e : Pushed f.r (j2016f8+7) f.root 0x2053e0 (R f.r (j2016f8+7) 4-8) 0x201722 :=
      call o h.dest rfl (g.at20171d h).1 0x3cbe b20171d (by decide)
    obtain ⟨j20171d,h,_⟩ := h.invoke e (g.at20171d h).2 (by decide)
      fun a => pageRun maps a (g.args20171d a)
    have h : Point f (j20171d+1) 0x201729 :=
      (h.step o op201722 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j20171d+2) 0x20172c :=
      (h.step o op201729 rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j20171d+3) (if cc (stage f.r (j20171d+2)) 5 then 0x2017a7 else 0x20172e) :=
      (h.step o op20172c rfl trivial (by decide) (by intro eq; cases eq)).1
    rcases pointCases h with hit | h
    · exact go2017a7 hit
    have h : Point f (j20171d+4) 0x201735 :=
      (h.step o op20172e rfl trivial (by decide) (by intro eq; cases eq)).1
    have h : Point f (j20171d+5) 0x201739 :=
      (h.step o op201735 rfl (g.at201735 h) (by decide) (by intro eq; cases eq)).1
    have h : Point f (j20171d+6) 0x201740 :=
      (h.step o op201739 rfl trivial (by decide) (by intro eq; cases eq)).1
    exact go201740 h
  exact @go2016ef

theorem commitBody (o : Ordinary f.r) (cb : RamfsReadCb f.r f.root depth file)
    (maps : UserMapPageCb f.r f.root) (reset : ProcResetCb f.r f.root)
    (g : CommitAccess f depth file) (go201872 : From f 0x201872 z) : From f 0x2016ef z := by
  exact commitBody_with o cb maps (fun a => resetRun reset a) g go201872

def commitFrame (r : KernelRun) (k : Nat) (root : Word) (s : Slot) : Body .commit :=
  ⟨r,afterUnmap (M r k) root s,k+8,bodyScope (R r k 4) (R r k 2) s⟩

theorem enterCommit (o : Ordinary r) (unmap : UnmapAllCb r root)
    (a : Entering r k root 0x2016d0 ret 11) (di : R r k 7 = Roles.procAddr s)
    (pro : Prologue r k root ret 0x2016e1 24) :
    ∃ l, Point (commitFrame r k root s) l 0x2016ef := by
  have v1 : Changed r (k+8) root 0x2016e4 14 (R r (k+8) 2) :=
    mov64RRStep o pro.dest 0x49 0xd6 (by decide) rfl b2016e1
  have v2 : Changed r (k+9) root 0x2016e7 15 (R r (k+9) 6) :=
    mov64RRStep o v1.dest 0x49 0xf7 (by decide) rfl b2016e4
  have v3 : Changed r (k+10) root 0x2016ea 3 (R r (k+10) 7) :=
    mov64RRStep o v2.dest 0x48 0xfb (by decide) rfl b2016e7
  have moves := (v1.still.trans v2.still).trans v3.still
  have same (d : BitVec 5) (n3 : d ≠ 3) (n14 : d ≠ 14) (n15 : d ≠ 15) :
      R r (k+11) d = R r (k+8) d :=
    (v3.other d n3).trans ((v2.other d n15).trans (v1.other d n14))
  have rsp := same 4 (by decide) (by decide) (by decide)
  have room : Space (M r (k+11)) (R r (k+11) 4) 2 := by
    rw [rsp,pro.ptr]
    apply flowSpace (pro.flow.trans (.plain moves))
    have eq : R r k 4 - 48 - 24 = R r k 4 - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8 - 8 := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    rw [eq]
    exact a.stack.free.rest.rest.rest.rest.rest.rest.rest.rest.rest
  have e : Pushed r (k+11) root 0x205620 (R r (k+11) 4-8) 0x2016ef :=
    call o v3.dest rfl room.fst 0x3f31 b2016ea (by decide)
  have stk : (R r (k+11) 4).toNat ≤ (R r k 4-48).toNat := by
    have lo := pro.words.first.lo
    rw [rsp,pro.ptr,BitVec.toNat_sub,show (24 : Word).toNat = 24 from rfl]
    omega
  have param := (e.regs 7 (by decide)).trans ((same 7 (by decide) (by decide) (by decide)).trans
    ((pro.regs 7 (by decide) (by decide)).trans di))
  obtain ⟨fl,lim⟩ := Transfer.pushAt e stk
  have front : Flow r (k+8) (k+12) (StackPart (R r k 4-48)) :=
    (Flow.plain moves).trans fl
  have whole := pro.flow.trans (front.allow (fun _ st =>
    ⟨st.1,Nat.lt_of_lt_of_le st.2 pro.le⟩))
  have sel : afterUnmap (M r (k+12)) root s = afterUnmap (M r k) root s := by
    have eq := flowMemLoadEq whole 0x20d1f0 32 (by decide) (by
      intro j lt hit
      have lo := hit.1
      rw [small_add (by change 0x20d1f0+j < _; omega)] at lo
      change 0x1200000 ≤ 0x20d1f0 + j at lo
      omega)
    unfold afterUnmap Sched.M
    rw [eq]
  obtain ⟨l,v,_,_⟩ := unmap.run e.dest e.ptr ⟨e.keep e.entry,e.top⟩
    (flowSpace fl room.rest) (by decide) param
  have le := sub8_le e.entry stk
  refine ⟨l,Transfer.rebase (sel ▸ v.dest : Reached r l (afterUnmap (M r k) root s) 0x2016ef)
    rfl,?_,?_, (by intro eq; cases eq),by intro eq; cases eq⟩
  · have start : Trail r (k+8) (k+12) (commitChanges s (R r k 4-48)) :=
      trailOfFlow front fun _ st => .inl (.inl st)
    refine start.trans (v.trail.widen ?_)
    rintro y (st|pg)
    · exact .inl (.inl ⟨st.1,Nat.lt_of_lt_of_le st.2 le⟩)
    · exact .inl (.inr (.inl pg))
  · exact v.ptr.trans ((BitVec.sub_add_cancel _ _).trans rsp)

structure Committed (r : KernelRun) (k l : Nat) (root ret : Word) (s : Slot) : Prop where
  returned : AbiReturn r k l (afterUnmap (M r k) root s) ret (R r k 4) (commitChanges s (R r k 4))
  tables : TablesPreserved r k l s

theorem image_commit (o : Ordinary r) (unmap : UnmapAllCb r root)
    (cb : RamfsReadCb r (afterUnmap (M r k) root s) depth file)
    (maps : UserMapPageCb r (afterUnmap (M r k) root s))
    (reset : ProcResetCb r (afterUnmap (M r k) root s))
    (a : Entering r k root 0x2016d0 ret 11) (di : R r k 7 = Roles.procAddr s)
    (g : CommitAccess (commitFrame r k root s) depth file) :
    ∃ l, Committed r k l root ret s := by
  have pro : Prologue r k root ret 0x2016e1 24 :=
    enterSix o ⟨a.dest,a.stack.limit (by decide),a.low⟩ 0x18
      b2016d0 b2016d1 b2016d4 b2016d6 b2016d8 b2016da b2016dc b2016dd
  obtain ⟨_,start⟩ := enterCommit o unmap a di pro
  refine commitBody (z := ∃ l, Committed r k l root ret s) o cb maps reset g ?_ start
  intro j h
  have tr : Trail r (k+8) j (Phase.commit.mask (bodyScope (R r k 4) (R r k 2) s)) := h.trail
  have out : Unwound r k j (j+8) (afterUnmap (M r k) root s) ret (R r j 0) :=
    leaveSix o h.dest 0x18 (h.ptr.trans pro.ptr)
      (savedFrame tr (by intro eq; cases eq) pro.words) a.low
      b201872 b201876 b201877 b201879 b20187b b20187d b20187f b201880
  have all : Trail r k (j+8) (commitChanges s (R r k 4)) :=
    ((trailOfFlow pro.flow (A := commitChanges s (R r k 4)) fun _ hit => .inl (.inl hit)).trans
      (tr.widen (widenStack .commit s (R r k 2) pro.le))).trans (trailStill out.steps)
  have lim : (R r k 4).toNat + 8 ≤ 0x1600000 := a.stack.words.first.hi
  exact ⟨_,⟨out.dest,out.ptr,out.saved,all⟩,commitTrail_preserves_tables all (by omega)⟩

theorem imageCommit_preserves_tables (o : Ordinary r) (unmap : UnmapAllCb r root)
    (cb : RamfsReadCb r (afterUnmap (M r k) root s) depth file)
    (maps : UserMapPageCb r (afterUnmap (M r k) root s))
    (reset : ProcResetCb r (afterUnmap (M r k) root s))
    (a : Entering r k root 0x2016d0 ret 11) (di : R r k 7 = Roles.procAddr s)
    (g : CommitAccess (commitFrame r k root s) depth file) :
    ∃ t, AbiReturn r k (k+t) (afterUnmap (M r k) root s) ret (R r k 4)
          (commitChanges s (R r k 4)) ∧
        TablesPreserved r k (k+t) s ∧ (Pipes.Frames r k 0 → Pipes.Waits r k 0 t) ∧
        ∀ j, k ≤ j → j < k+t → NoIssue r j := by
  obtain ⟨l,v⟩ := image_commit o unmap cb maps reset a di g
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v.returned.trail.order
  exact ⟨t,v.returned,v.tables,v.tables.waits k 0 t rfl rfl,v.returned.trail.quiet⟩

end JobChannel.HTTPS.Agent.Low.ElfExec
