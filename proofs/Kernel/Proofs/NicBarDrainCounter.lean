import Kernel.Proofs.NicBarDrainSites
import Kernel.Proofs.NicBarGroupInspect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Output)
open LoaderBoundary.Direction (Guard mark)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {p more stop : Addr} {v : View} {n : Nat}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {x : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
private theorem retryPc (p fall : Addr) (f : StatusFlags) (bound : n < 16) :
    (if condHolds 5 (decSpec f ((bump (n+1)).setWidth 32)).2 then p else fall) =
      if n = 0 then fall else p := by
  have eq : BitVec.ofNat 32 n = 0#32 ↔ n = 0 := by
    constructor
    · intro hz
      have val := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
      exact val
    · rintro rfl
      rfl
  have prior : (bump (n+1)).setWidth 32 - 1 = BitVec.ofNat 32 n := Console.Decide.prior n
  have branch (r : BitVec 32) : condHolds 5 (decSpec f r).2 = !(r - 1 == 0) :=
    RandomRun.dec_ne f r
  rw [branch,prior]
  by_cases z : n = 0
  · simp [z]
  · simp [z,mt eq.mp z]

omit [Kernel.Proofs.NetworkConfig] in
theorem Counter.decGuard (code : Counter p more stop) (ip : v.pc = more)
    (count : v.regs[1] = bump (n+1)) (bound : n < 16) :
    Guard 2 v (Output (if n = 0 then more+2+2 else p) (Vector.set v.regs 1 (bump n)) v.ram) := by
  apply LoaderBoundary.Direction.Checked.NicExec.GuardCert.atPc ip
  refine .issue (mark _ _ _ (payloadSite code.dec (by decide) (by decide))
    (by intro u _; exact dfBit_store _ u.flags)) rfl trivial (fun _ => .nil) fun _ => ?_
  let f := StatusFlags.ofRFLAGS v.flags
  change Guard 1 ⟨more+2,Vector.set v.regs 1 ((v.regs[1].setWidth 32 - 1).setWidth 64),
    (decSpec f (v.regs[1].setWidth 32)).2.store v.flags,v.ram⟩ _
  refine LoaderBoundary.Direction.Checked.NicExec.GuardCert.jcc
    (mark _ _ _ (payloadSite code.retry (by decide) (by decide)) (fun _ _ => rfl))
    p (more+2+2) code.target rfl code.low rfl (.done ⟨?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store,count,retryPc p _ f bound]
  · have value : (v.regs[1].setWidth 32 - 1).setWidth 64 = bump n := by
      have prior : (bump (n+1)).setWidth 32 - 1 = BitVec.ofNat 32 n := Console.Decide.prior n
      rw [count,prior]
      exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
    change Vector.set v.regs 1 ((v.regs[1].setWidth 32 - 1).setWidth 64) = _
    rw [value]

omit [Kernel.Proofs.NetworkConfig] in
theorem Counter.fullGuard (code : Counter p more stop) (ip : v.pc = more+2+2) :
    Guard 2 v (Output stop (Vector.set v.regs 2 2) v.ram) := by
  obtain ⟨d,finish,jump,target,low,move,last⟩ := code.full
  have safe := payloadSite jump (show 0 < 2 by decide)
    (show (some 0xeb : Option UInt8) ≠ some 0x55 by decide)
  refine .issue (mark _ _ _ safe (fun _ _ => rfl)) ip ?_ (fun _ => .nil) fun _ => ?_
  · change (v.pc+2+d.signExtend 64).toNat < 2^30
    rw [ip,target]
    exact low
  · change Guard 1 ⟨v.pc+2+d.signExtend 64,v.regs,v.flags,v.ram⟩ _
    rw [ip,target]
    exact .issue (mark _ _ _ (payloadSite move (by decide) (by decide))
      (fun _ _ => rfl)) rfl trivial (fun _ => .nil) fun _ => .done ⟨last,rfl,rfl⟩

structure Counted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p stop : Addr) (n i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  keep : KeepsRegs [1,2] x.cpu.GPR y.cpu.GPR
  count : y.cpu.GPR[1] = bump n
  next : y.cpu.RIP = if n = 0 then stop else p
  full : n = 0 → y.cpu.GPR[2] = 2

theorem Counter.plan (code : Counter p more stop) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = more)
    (count : x.cpu.GPR[1] = bump (n+1)) (bound : n < 16) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Counted w e sig p stop n i x) := by
  have cert := code.decGuard (v := view x) ip count bound
  apply (groupRegisters (i := i) (sig := sig) he ready cert.direction
    (fun _ post => post.2.2)).plan.bind
  rintro k a ⟨part,v,⟨pc,regs,_⟩,mt⟩
  have eq : a.cpu.GPR = Vector.set x.cpu.GPR 1 (bump n) := mt.regs.trans regs
  by_cases done : n = 0
  · have last := code.fullGuard (v := view a) (mt.pc.trans (pc.trans (ite_eq_left done)))
    apply (groupRegisters (i := k) (sig := sig) he part.ready last.direction
      (fun _ post => post.2.2)).plan.weaken
    rintro j y ⟨tail,u,⟨exit,after,_⟩,matchesY⟩
    have final : y.cpu.GPR = Vector.set a.cpu.GPR 2 2 := matchesY.regs.trans after
    refine ⟨part.trans tail,?_,?_,(matchesY.pc.trans exit).trans (ite_eq_left done).symm,?_⟩
    · intro t ht free
      simp at free
      simp (disch := omega) only [final,eq,Vector.getElem_set_ne]
    · simp [final,eq]
    · intro _
      simp [final]
  refine .here ⟨part,?_,?_,(mt.pc.trans (pc.trans (ite_eq_right done))).trans
    (ite_eq_right done).symm,fun zero => (done zero).elim⟩
  · intro t ht free
    simp at free
    simp (disch := omega) only [eq,Vector.getElem_set_ne]
  · simp [eq]

end Kernel.Proofs.Direct.NicBar.Drain
