import Kernel.Proofs.RunMacAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j n : Nat} {o : StepObs} {m : Ram}
  {pc next base : Addr} {r : BitVec 5} {off : Nat} {v : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem noQueues (s : Standby b) : b.nic.dev.tx = none ∧ b.nic.dev.rx = none := by
  rcases s.dev with h | h <;> rw [h] <;> exact ⟨rfl,rfl⟩

theorem Cursor.pollStep (h : Cursor w e sig b₀ i b) (hw : valid w) (s : Standby b)
    (edge : Edge e sig i b c o) (check : Checked w e sig i b c o)
    (ret : retiredMemory e (raiseSignal (sig i) b) = some m)
    (fr : Frame (Service.PollByte b.nic.cfg) b.cpu.external m) :
    Cursor w e sig b₀ (i+1) c ∧ Standby c := by
  have post := (s.step edge ret fr).2.2.1
  have act := Issued.bar check
  refine ⟨h.step hw edge act.1 ?_ act.2,post⟩
  obtain ⟨t,bus,_,out⟩ := retired_iff.mp edge
  have eq := Option.some.inj (ret.symm.trans bus.ram)
  subst m
  have fields := raised_fields (sig i) b
  have idle := (s.raise (sig i)).idle (t := t) (e := e)
    (by rw [fields.1,fields.2.2.2.2.1]; exact fr)
  rw [out]
  refine ⟨idle.tx,idle.rx,?_,noQueues s,noQueues post⟩
  intro _ mem
  rw [idle.mmio] at mem
  cases mem

theorem Cursor.config (h : Cursor w e sig b₀ i b) (s : Standby b)
    (out : Result w e sig next off (.imm v) i b j c) (word : ConfigWord off) :
    Cursor w e sig b₀ j c := by
  obtain ⟨k,x,u,rfl,path,_,_,edge,ret⟩ := out.last
  have hw := out.ready.cpu.world
  have prev := path.fold (fun l y => Cursor w e sig b₀ l y ∧ Standby y) ⟨h,s⟩ (by
    rintro l y z obs ⟨cur,stand⟩ step irq
    obtain ⟨t,bus,fr⟩ := irq.retired
    exact cur.pollStep hw stand step (.inl irq) bus.ram
      (fr.mono fun p hp => barOutside y.nic.cfg p (Service.poll_bar _ _ hp)))
  exact (prev.1.pollStep hw prev.2 edge (.inr ⟨_,_,_,ret⟩) ret.ram (word.frame _ _ v)).1

def Program (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ b : PlatformState) (pc : Addr) (m : Ram) : Resume.Post :=
  fun j c => Cursor w e sig b₀ j c ∧ Programmed w e b pc m j c

theorem Cursor.beginConfig (h : Cursor w e sig b₀ i b) (pre : Ready w e b)
    (start : Standby b) (ip : b.cpu.RIP = pc) :
    Resume.PlanCost e sig (Checked w e sig) 0 i b (Program w e sig b₀ b pc b.cpu.external) :=
  .here ⟨h,pre,start,ip,rfl,rfl,rfl,rfl,.refl _⟩

theorem write (he : EnvValid c6iMetalLayout e)
    (prev : Resume.PlanCost e sig (Checked w e sig) n i b (Program w e sig b₀ b pc m))
    (site : NicBar.At pc next r base off (.imm v)) (reg : (view b).reg r = base)
    (word : ConfigWord off) :
    Resume.PlanCost e sig (Checked w e sig) (n+1) i b
      (Program w e sig b₀ b next (NicBar.store m off v)) := by
  refine prev.bind (m := 1) ?_
  rintro k x ⟨h,pre⟩
  have current : (view x).reg r = base := by
    have regs : (view x).regs = (view b).regs := pre.regs
    rw [View.reg,regs]
    exact reg
  apply (site.plan (i := k) (sig := sig) he pre.ready pre.pc current).weaken
  intro j c result
  obtain ⟨nic,fr,idle,cursor⟩ := result.config pre.standby word
  exact ⟨h.config pre.standby result word,result.ready,idle,result.pc,result.regs.trans pre.regs,
    result.flags.trans pre.flags,nic.trans pre.nic,cursor.trans pre.cursor,
    (pre.frame.storeBoth (ptr off) v).trans fr⟩

theorem Cursor.responsePlan (cur : Cursor w e sig b₀ i b) (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (start : Standby b) (ip : b.cpu.RIP = 0x208cbe) (reg : (view b).reg 14 = 0xa8000040) :
    Resume.PlanCost e sig (Checked w e sig) 2 i b (fun j c =>
      Cursor w e sig b₀ j c ∧ Programmed w e b 0x208cce (programResponse b.cpu.external) j c ∧
      regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000) := by
  have p := cur.beginConfig h start ip
  have p := write he p ip208cbe reg (by unfold ConfigWord; decide)
  have p := write he p ip208cc6 reg (by unfold ConfigWord; decide)
  refine p.weaken ?_
  rintro j c ⟨after,post⟩
  refine ⟨after,post,?_⟩
  rw [reg_frame (restFrame c.nic.cfg post.frame) (by decide) (by decide)]
  exact response_addr _ _

theorem Cursor.adminPlan (cur : Cursor w e sig b₀ i b) (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (start : Standby b) (ip : b.cpu.RIP = 0x208de8) (reg : (view b).reg 14 = 0xa8000040)
    (response : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Checked w e sig) 7 i b (fun j c =>
      Cursor w e sig b₀ j c ∧ Programmed w e b 0x208e20 (programAdmin b.cpu.external) j c ∧
      AdminRegs c.nic.cfg c.cpu.external ∧
      regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000) := by
  have p := cur.beginConfig h start ip
  have p := write he p ip208de8 reg (by unfold ConfigWord; decide)
  have p := write he p ip208df0 reg (by unfold ConfigWord; decide)
  have p := write he p ip208df8 reg (by unfold ConfigWord; decide)
  have p := write he p ip208e00 reg (by unfold ConfigWord; decide)
  have p := write he p ip208e08 reg (by unfold ConfigWord; decide)
  have p := write he p ip208e10 reg (by unfold ConfigWord; decide)
  have p := write he p ip208e18 reg (by unfold ConfigWord; decide)
  refine p.weaken ?_
  rintro j c ⟨after,post⟩
  have fr : Frame (Service.Shadow.Rest c.nic.cfg) (programAdmin b.cpu.external) c.cpu.external :=
    restFrame _ post.frame
  refine ⟨after,post,(admin_regs _ _).frame fr,?_⟩
  rw [reg_frame fr (by decide) (by decide),post.nic]
  simp (disch := decide) only [programAdmin,store_other]
  exact response

end Kernel.Proofs.Direct.RunMac
