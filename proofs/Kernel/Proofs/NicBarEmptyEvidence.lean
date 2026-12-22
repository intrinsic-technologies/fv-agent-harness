import Kernel.Proofs.NicBarEmptyCompare
import Kernel.Proofs.NicBarOnline

namespace Kernel.Proofs.Direct.NicBar.Empty
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure AtLoad (h : Nat) (x : PlatformState) : Prop where
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  index : x.cpu.GPR[1].toNat = 64 * (h%16)
  count : x.cpu.GPR[0].toNat = h
  bp : x.cpu.GPR[5] = 0x123ffd0
  word : memLoad x.cpu.external 0x123ffa4 32 = 1

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {t i j h : Nat} {o : StepObs} {up : Bool}

theorem AtLoad.stack (atLoad : AtLoad h x) :
    (∀ off < 4, c6iMetalLayout.bootTables.contains
      (regRbp x.cpu - 0x2c#64 + BitVec.ofNat 64 off)) ∧
    ramReadU32 x.cpu.external (regRbp x.cpu - 0x2c#64) = 1 := by
  have eq : regRbp x.cpu - 0x2c#64 = 0x123ffa4#64 := by
    rw [regRbp,atLoad.bp]
    decide
  rw [eq]
  constructor
  · have all : ∀ d : Fin 4, c6iMetalLayout.bootTables.contains
        (0x123ffa4#64 + BitVec.ofNat 64 d.val) := by decide +kernel
    exact fun off lt => all ⟨off,lt⟩
  · let m : Uart.Bus := ⟨x.cpu.external,0,[],[]⟩
    exact UInt32.toBitVec_inj.mp ((BusMemory.load_dword m 0x123ffa4 (by decide)).symm.trans
      ((BusMemory.load_ram m 0x123ffa4 32 (by decide)).trans atLoad.word))

variable [Kernel.Proofs.NetworkConfig]

theorem AtLoad.values (atLoad : AtLoad h x)
    (load : NicAdmin.LoadWitness w e sig 0x2093f0 op t x z o) :
    z.cpu.GPR[0].toNat = h ∧
      z.cpu.GPR[1].toNat = (ramReadByte x.cpu.external (eventDst h + 4)).toNat := by
  rw [(sampleLoad load atLoad.base atLoad.index).2,Vector.getElem_set_ne _ _ (show 1 ≠ 0 by decide),
    Vector.getElem_set_self]
  exact ⟨atLoad.count,loadedNat (ramReadByte x.cpu.external (eventDst h + 4)).toBitVec (by decide)⟩

theorem Test.equal (test : Test w e sig i z j y) (ok : y.cpu.RIP = 0x209407) :
    z.cpu.GPR[0].toNat / 16 % 2 = z.cpu.GPR[1].toNat % 2 := by
  apply Classical.byContradiction
  intro ne
  have no : y.cpu.RIP = 0x208ed0 := test.next.trans (ite_eq_left ne)
  rw [ok] at no
  exact (by decide : (0x209407 : Addr) ≠ 0x208ed0) no

theorem AtLoad.sample (atLoad : AtLoad h x)
    (load : NicAdmin.LoadWitness w e sig 0x2093f0 op t x z o)
    (actual : traceWith e sig b t = x) (cov : CoveredPrefix e sig b t)
    (state : EventState h up x) (test : Test w e sig (t+1) z j y) (ok : y.cpu.RIP = 0x209407) :
    EmptySample (traceWith e sig b) t h ∧ x.nic.dev.ctrl.produced = h := by
  obtain ⟨ax,cx⟩ := atLoad.values load
  have same := test.equal ok
  rw [ax,cx] at same
  have count : x.nic.dev.ctrl.produced = h := by
    have owner := state.ring.owner
    have used := state.ring.used
    unfold eventPhase at owner
    omega
  have next := (load.edge.actual actual cov).2.1
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,count⟩
  · rw [actual]; exact load.before.cpu.core.priv
  · rw [actual]; exact load.ip
  · rw [next]; exact (sampleLoad load atLoad.base atLoad.index).1
  · rw [actual]; exact atLoad.base
  · rw [actual]; exact atLoad.count
  · rw [actual]; exact atLoad.index
  · rw [actual]; exact state.ring.empty.mpr count
  · rw [actual,next]; exact cx
  · rw [actual]; exact atLoad.stack.1
  · rw [actual]; exact atLoad.stack.2

theorem Test.emptyBranch (test : Test w e sig i z j y)
    (actual : traceWith e sig b i = z) (cov : CoveredPrefix e sig b i)
    (ax : z.cpu.GPR[0].toNat = h) (ok : y.cpu.RIP = 0x209407) :
    ∃ l, i+4 ≤ l ∧ j = l+1 ∧ EmptyBranch (traceWith e sig b) l h := by
  obtain ⟨l,s,obs,lo,rfl,path,priv,pc,regs,edge⟩ := test.branch
  obtain ⟨covered,atL,_⟩ := path.traced actual cov
  have next := (edge.actual atL covered).2.1
  have same := test.equal ok
  refine ⟨l,lo,rfl,?_,?_,?_,?_,?_⟩
  · rw [atL]; exact priv
  · rw [atL]; exact pc
  · rw [next]; exact ok
  · rw [atL,regRax,regs,compared_ax,ax]
  · rw [atL,regRcx,regs,compared_cx,← same,ax]

theorem AtLoad.observation (atLoad : AtLoad h x)
    (load : NicAdmin.LoadWitness w e sig 0x2093f0 op t x z o)
    (actual : traceWith e sig b t = x) (cov : CoveredPrefix e sig b t)
    (state : EventState h up x) (test : Test w e sig (t+1) z j y) (ok : y.cpu.RIP = 0x209407) :
    ∃ l, t < l ∧ j = l+1 ∧ EmptySample (traceWith e sig b) t h ∧
      EmptyBranch (traceWith e sig b) l h ∧ x.nic.dev.ctrl.produced = h ∧
      Span e sig (RunService.NoDoorbell e sig) t x j y := by
  obtain ⟨covered,atZ,_⟩ := load.edge.actual actual cov
  obtain ⟨l,lo,last,branch⟩ := test.emptyBranch atZ covered (atLoad.values load).1 ok
  obtain ⟨read,count⟩ := atLoad.sample load actual cov state test ok
  exact ⟨l,by omega,last,read,branch,count,sampleSpan load test.path⟩

end Kernel.Proofs.Direct.NicBar.Empty
