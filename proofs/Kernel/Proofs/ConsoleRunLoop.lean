import Kernel.Proofs.ConsoleRunRound

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x y : View} {n m i j : Nat} {mask : UInt8}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState}

theorem LoopAt.restart (loop : LoopAt n mask x)
    (regs : KeepsRegs [0,1,9,10] x.regs y.regs)
    (pc : y.pc = 0x20a4a0) (count : y.regs[1] = bump m) : LoopAt m mask y := by
  refine ⟨pc,count,(regs 2 (by decide) (by decide)).trans loop.port,
    (regs 6 (by decide) (by decide)).trans loop.one,?_,
    (regs 8 (by decide) (by decide)).trans loop.zero⟩
  rw [regs 7 (by decide) (by decide),loop.arg]

variable [Kernel.Proofs.NetworkConfig]

theorem countdown (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (ip : (view b).pc = 0x20a4bc) (count : (view b).regs[1] = bump (n+1))
    (bound : n < 200000) :
    Resume.PrefixPlan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ (Finished e sig b₀ mask j c ∨
        ((view c).pc = 0x20a4a0 ∧ (view c).regs[1] = bump n ∧ 0 < n))) := by
  have cert := Decide.countExit ip count bound
  have post := pos.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.toPrefix.weaken
  intro j c result
  have frame := result.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,out,mt,_⟩ := result.final
  refine ⟨⟨result.pos,result.le,result.silent,frame,?_⟩,?_⟩
  · rw [mt.regs]
    exact out.keep.mono (by simp)
  · rcases out.result with ⟨pc,zero⟩ | ⟨pc,remaining,positive⟩
    · exact .inl ⟨mt.pc.trans pc,.inl (by rw [mt.regs,zero])⟩
    · exact .inr ⟨mt.pc.trans pc,by rw [mt.regs,remaining],positive⟩

theorem spin (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (loop : LoopAt n mask (view b)) (positive : 0 < n) (bound : n ≤ 200000) :
    Resume.PrefixPlan e sig (ReportStep dest w e sig b₀) i b (fun j c =>
      Passed w e sig b₀ i b j c ∧ Finished e sig b₀ mask j c) := by
  induction n generalizing i b with
  | zero => omega
  | succ n ih =>
    apply (sample (dest := dest) he pos loop).bind
    rintro j a ⟨pass,done | ⟨ip,count⟩⟩
    · exact .here ⟨pass,done⟩
    apply (countdown (mask := mask) (dest := dest) he pass.pos ip count (by omega)).bind
    rintro k c ⟨decrement,done | ⟨pc,remaining,nonzero⟩⟩
    · exact .here ⟨pass.trans decrement,done⟩
    have path := pass.trans decrement
    have again := loop.restart path.keep pc remaining
    exact (ih path.pos again nonzero (by omega)).weaken fun result =>
      ⟨path.trans result.1,result.2⟩

end Kernel.Proofs.Direct.Console.Wait
