import Kernel.Proofs.ConsoleRunAnswer
import Kernel.Proofs.ConsoleRunRegister
import Kernel.Proofs.ConsoleRunFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {x y : View} {n i j k : Nat} {mask status : UInt8}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem classifySample (ip : x.pc = 0x20a4a4)
    (sample : x.regs[10] = status.toBitVec.setWidth 64)
    (arg : x.regs[7].setWidth 8 = mask.toBitVec) (one : x.regs[6] = 1) (zero : x.regs[8] = 0) :
    NicExec.GuardCert (1+(2+(3+(if status.toBitVec = 0xff then 0 else 2)))) x (Decide.Answer status mask x) := by
  refine (copy ip sample).bind (m := 2+(3+(if status.toBitVec = 0xff then 0 else 2))) ?_
  rintro a ⟨pc,s,r,keep,ram⟩
  have d : a.regs[7].setWidth 8 = mask.toBitVec := by rw [keep 7 (by decide) (by decide),arg]
  have u := (keep 6 (by decide) (by decide)).trans one
  have v := (keep 8 (by decide) (by decide)).trans zero
  exact (Decide.answer pc s r d u v).weaken fun _ result =>
    ⟨result.result,(keep.mono (by simp)).trans result.keep,result.ram.trans ram⟩

structure Passed (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  keep : KeepsRegs [0,1,9,10] (view b).regs (view c).regs

theorem Passed.trans (h : Passed w e sig b₀ i b j a) (g : Passed w e sig b₀ j a k c) :
    Passed w e sig b₀ i b k c :=
  ⟨g.pos,Nat.le_trans h.le g.le,h.silent.trans g.silent,h.frame.trans g.frame,h.keep.trans g.keep⟩

def Finished (e : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState)
    (mask : UInt8) (j : Nat) (c : PlatformState) : Prop :=
  (view c).pc = 0x20a4c2 ∧ ((view c).regs[0] = 0 ∨ ((view c).regs[0] = 1 ∧
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask))

omit [Kernel.Proofs.NetworkConfig] in
theorem LoopAt.sampled (h : LoopAt n mask (view b)) (pc : (view c).pc = 0x20a4a4)
    (rs : (view c).regs = (view b).put 10 (status.toBitVec.setWidth 64)) :
    KeepsRegs [10] (view b).regs (view c).regs ∧
      NicExec.GuardCert (1+(2+(3+(if status.toBitVec = 0xff then 0 else 2)))) (view c)
        (Decide.Answer status mask (view c)) := by
  change (view c).regs = Vector.set (view b).regs 10 (status.toBitVec.setWidth 64) at rs
  have keep : KeepsRegs [10] (view b).regs (view c).regs := by
    intro p hp ne
    simp at ne
    simp [rs,Ne.symm ne]
  refine ⟨keep,classifySample pc ?_ ?_ ((keep 6 (by decide) (by decide)).trans h.one)
    ((keep 8 (by decide) (by decide)).trans h.zero)⟩
  · simp [rs]
  · rw [keep 7 (by decide) (by decide),h.arg]

theorem sample (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (loop : LoopAt n mask (view b)) :
    Resume.PrefixPlan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ (Finished e sig b₀ mask j c ∨
        ((view c).pc = 0x20a4bc ∧ (view c).regs[1] = bump n))) := by
  have arg : (regRdi b.cpu).toNat % 256 = mask.toNat := by
    have eq := congrArg BitVec.toNat loop.arg
    rw [BitVec.toNat_setWidth] at eq
    exact eq
  have plan := poll (dest := dest) he pos ⟨loop.ip,loop.port⟩ arg
  apply (plan.toPrefix.map (Q := ReportStep dest w e sig b₀) (fun _ _ _ _ _ h => Or.inr h)).bind
  rintro j a ⟨mid,quiet,mem,k,le,rfl,ip,regs,_,ready⟩
  obtain ⟨saved,cert⟩ := loop.sampled (c := a) (status := e.uartStatus k) ip regs
  have post := mid.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.toPrefix.weaken
  intro l c result
  have frame := result.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,answer,matchY,_⟩ := result.final
  have keep : KeepsRegs [0,9,10] (view b).regs (view c).regs := by
    rw [matchY.regs]
    exact (saved.mono (by simp)).trans (answer.keep.mono (by simp))
  refine ⟨⟨result.pos,Nat.le_trans (Nat.le_succ_of_le le) result.le,quiet.trans result.silent,
    mem.trans frame,keep.mono (by simp)⟩,?_⟩
  rcases answer.result with ⟨pc,exitVal⟩ | again
  · left
    refine ⟨matchY.pc.trans pc,?_⟩
    rw [matchY.regs]
    exact exitVal.imp_right fun pair => ⟨pair.1,result.ready (ready pair.2.1 pair.2.2)⟩
  · exact .inr ⟨matchY.pc.trans again,(keep 1 (by decide) (by decide)).trans loop.count⟩

end Kernel.Proofs.Direct.Console.Wait
