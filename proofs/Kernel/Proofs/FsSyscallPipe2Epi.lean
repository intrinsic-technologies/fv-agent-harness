import Kernel.Proofs.FsSyscallPipe2Ctx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c0 : PlatformState} {l l0 : Nat} {i : Fin 16} {U : Fin 4 → Prop} {x u y : View}

structure Pipe2Mid (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (l : Nat) (h : PlatformState) (x u : View) (l0 : Nat)
    (c0 : PlatformState) : Prop where
  seg : Pipe2Seg U w e sig b l h l0 c0
  keep : Frame (Pipe2Keep i) h.cpu.external c0.cpu.external
  recs : Frame FsRun.Records h.cpu.external c0.cpu.external
  words : Direct.UserCopy.Words 0x123fee8 0x200cae u (view c0).ram
  saves : KeepsRegs [0] x.regs u.regs

omit [Kernel.Proofs.NetworkConfig] in
theorem inputs_back {P : Addr → Prop} {m n : Ram} (f : Frame Inputs m n) (sub : ∀ q, P q → Inputs q) :
    Frame P n m :=
  fun q hq => (f q (sub q hq)).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem words_inputs {m n : Ram} (h : Direct.UserCopy.Words 0x123fee8 0x200cae u m)
    (f : Frame Inputs m n) : Direct.UserCopy.Words 0x123fee8 0x200cae u n :=
  SlotModel.FsRun.Pipe2.words_frame h f fun p lo hi => saved_inputs p lo hi

omit [Kernel.Proofs.NetworkConfig] in
theorem words_back {m n : Ram} (h : Direct.UserCopy.Words 0x123fee8 0x200cae u n)
    (f : Frame Inputs m n) : Direct.UserCopy.Words 0x123fee8 0x200cae u m :=
  SlotModel.FsRun.Pipe2.words_frame h (inputs_back f fun _ hq => hq) fun p lo hi => saved_inputs p lo hi

theorem pipe2Epi (ctx : Pipe2Ctx w e i a h x) (mid : Pipe2Mid U w e sig b i l h x u l0 c0)
    (my : Matches y (view c0)) (pc : y.pc = 0x202d09) (sp : y.regs[4] = 0x123fed0)
    (rax : y.regs[0] = 0xffffffffffffffea ∨ y.regs[0] = 0xfffffffffffffff2 ∨
      y.regs[0] = 0xffffffffffffffe8) :
    ∃ m, Resume.PlanCost e sig (Pipe2Tick U w e sig b) m l0 c0
      (fun l2 c => Pipe2Done U w e sig b i l h x l2 c) := by
  obtain ⟨ready,hm,root,_,_⟩ := ctx.at mid.seg mid.keep
  have r (t : Nat) (ht : t < 32) : (view c0).regs[t] = y.regs[t] := by rw [my.regs]
  have pc0 : (view c0).pc = 0x202d09 := my.pc.trans pc
  have sp0 : (view c0).regs[4] = 0x123fed0 := (r 4 (by decide)).trans sp
  have cert := SlotModel.FsRun.Pipe2.epilogueK pc0 sp0 mid.words
  refine ⟨8,(Pipe2Seg.widen (U := U) (pipe2StackSeg (b := b) (l := l0) (i := i) ctx.he ctx.hw
    ready mid.seg.kernel hm root cert)).weaken ?_⟩
  rintro l2 c ⟨seg2,z,⟨v,keep4,ram,ret⟩,mem,pcz,regsz⟩
  have zr (t : Nat) (ht : t < 32) : (view c).regs[t] = z.regs[t] := by rw [regsz]
  have back (q : Addr) : peek z.ram q = peek c0.cpu.external q :=
    congrArg (fun m => peek m q) (ret.mem.trans ram)
  have keepC : Frame (Pipe2Keep i) c0.cpu.external c.cpu.external :=
    fun q hq => (mem q hq.1).trans (back q)
  have recC : Frame FsRun.Records c0.cpu.external c.cpu.external :=
    fun q hq => (mem q (FsRun.Records.input hq)).trans (back q)
  have ax : (view c).regs[0] = y.regs[0] := by
    rw [zr 0 (by decide),ret.regs 0 (by decide) (by decide),keep4 0 (by decide) (by decide),
      r 0 (by decide)]
  refine ⟨mid.seg.trans seg2,pcz.trans ret.pc,?_,?_,?_,mid.keep.trans keepC,
    fun rt => rt.frame (mid.recs.trans recC),?_,
    .inl (FsRun.TableBytes.channels ((mid.recs.trans recC).mono fun _ => FsRun.TableBytes.records))⟩
  · exact (zr 4 (by decide)).trans (ret.sp.trans (by decide))
  · rw [zr 3 (by decide),ret.bx]
    exact mid.saves 3 (by decide) (by decide)
  · rw [zr 15 (by decide),ret.r15]
    exact mid.saves 15 (by decide) (by decide)
  · rw [ax]
    rcases rax with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))

end Kernel.Proofs.Direct.RunGuardCold.Fresh
