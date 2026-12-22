import Harness.Proofs.ProcessWorkRunSafe

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Harness.Proofs.ProcessWorkRun
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open JobChannel.Harness Harness.Spec.Runtime Harness.Spec.Headline JobChannel.Gate
open Kernel.Spec.Guarantees
open ProcessView (nr)
open ToolsShared Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (Parent PumpCall PumpPrefix)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state
variable {r : KernelRun} {k n i j pc : Nat} {f : Frame} {s t : CPU}
    {es : List ResultIO.Event} {a : Tools.Action}

structure ForkFrame (r : KernelRun) (a : Tools.Action) (s : CPU)
    (first : ResultIO.Event) (t : CPU) : Prop where
  paired : Paired r first
  parent : Parent a s t 0x1c56
  descriptors : Descriptors t
  request : Request t 0x1c56
  number : gpr t 0 = 22

structure Observed (r : KernelRun) (_k _n _i : Nat) (_f : Frame) (a : Tools.Action)
    (s : CPU) (es : List ResultIO.Event) (j : Nat) (t : CPU) : Prop where
  pipe : nr r.state j = 27 → es = [] ∧ AtPipe s t
  fork : nr r.state j = 22 → ∃ first : ResultIO.Event, es = [first] ∧
    ForkFrame r a s first t
  file : ToolIO.FileNumber (r.state j) 1 → nr r.state j = 22

private theorem onlyPipe (numbers : nr r.state j ∈ [0,5,24,27,30])
    (use : nr r.state j = 0 ∨ nr r.state j = 5 →
      ToolIO.PipeFd (r.state j) 1 (r.state j).cpu.GPR[7].toNat) :
    ¬ ToolIO.FileNumber (r.state j) 1 := by
  intro file
  simp only [ToolIO.FileNumber,List.mem_cons,List.not_mem_nil,or_false] at file
  simp only [List.mem_cons,List.not_mem_nil,or_false] at numbers
  unfold nr at numbers use
  rcases file with range | special | ⟨fd,missing⟩ | ⟨dup,_⟩
  · omega
  · omega
  · exact missing (use (by omega))
  · omega

private theorem closed {d : Nat} (num : nr r.state j = 5)
    (arg : (r.state j).cpu.GPR[7].toNat = d)
    (pipe : ToolIO.PipeFd (r.state j) 1 d) : Observed r k n i f a s es j t :=
  ⟨by intro; omega,by intro; omega,fun file =>
    (onlyPipe (by rw [num]; decide) (fun _ => arg.symm ▸ pipe) file).elim⟩

theorem StartCall.observe (call : StartCall r a s es t pc)
    (req : Request t pc) (retained : Capture.PendingRetention r k n) (past : Past r k j i f es)
    (hi : j ≤ k+n) (here : ProcessTools.Sample r j 1 t) :
    Observed r k n i f a s es j t := by
  have arg : (r.state j).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
  cases call with
  | pipe p =>
    have num : nr r.state j = 27 := by rw [nr,here.rax,p.number]; rfl
    exact ⟨fun _ => ⟨rfl,p⟩,by intro; omega,fun file =>
      (onlyPipe (by rw [num]; decide) (by intro; omega) file).elim⟩
  | fork parent desc number pipe =>
    have num : nr r.state j = 22 := by rw [nr,here.rax,number]; rfl
    exact ⟨by intro; omega,fun _ => ⟨_,rfl,pipe,parent,desc,req,number⟩,fun _ => num⟩
  | shut number fd history =>
    obtain ⟨row,made⟩ := history.created
    have writer := pendingEnd (write := true) retained past hi here.user history.pipe
      history.free made (by
        intro e mem
        rw [List.mem_singleton] at mem
        subst e
        exact .inl history.number)
    exact closed (d := 3) (by rw [nr,here.rax,number]; rfl)
      (by rw [arg,fd]; rfl) (pipeFd writer)
  | close number fd history five three =>
    obtain ⟨row,made⟩ := history.created
    have reader := pendingEnd (write := false) retained past hi here.user history.pipe
      history.free made (by
        intro e mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact .inl history.number
        · exact .inr (.inr (.inr ⟨five,fun eq => absurd (three.symm.trans eq) (by decide)⟩)))
    exact closed (d := 2) (by rw [nr,here.rax,number]; rfl)
      (by rw [arg,fd]; rfl) (pipeFd reader)

theorem pumpObserve (start : FirstUser r.state k) (retained : Capture.PendingRetention r k n)
    (past : Past r k j i f es) (hi : j ≤ k+n) (here : ProcessTools.Sample r j 1 t)
    (call : PumpCall t)
    (opened : gpr t 0 = 0 ∨ gpr t 0 = 30 ∨ gpr t 0 = 5 → PumpPrefix r k es) :
    Observed r k n i f a s es j t := by
  have nums : nr r.state j ∈ [0,5,24,30] := by rw [nr,here.rax]; exact call.number
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  refine ⟨by intro; omega,by intro; omega,fun file => False.elim (onlyPipe ?_ ?_ file)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro eq
    have caseFd : gpr t 0 = 0 ∨ gpr t 0 = 5 := by
      rw [← here.rax]
      exact eq.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
    have ctx := opened (caseFd.imp_right Or.inr)
    have arg : (r.state j).cpu.GPR[7] = gpr t 7 := (here.equal.regs.gpr 7).symm
    rw [arg,call.fd caseFd]
    exact (pumpEnd retained start past hi here.user ctx).1

end Harness.Proofs.ProcessWorkRun
