import Kernel.Proofs.NicAdminPollLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {q : Probe} {s next : Addr} {t : RetryLayout}
  {stamp tag : Fin 32} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem kept_rate (hw : valid w) (fr : Frame (Kept w) m n) :
    NanoTime.mhz n = NanoTime.mhz m := by
  unfold NanoTime.mhz
  apply fr.load
  refine ⟨by decide,by decide,fun p l u => ?_⟩
  refine ⟨⟨Inputs.stable hw (NanoTime.mhz_input.2.2 p l u),?_⟩,?_⟩
  · intro hp
    unfold NicMemory at hp
    rw [nic_addr hw] at hp
    change DeviceSafe p at hp
    unfold DeviceSafe at hp
    simp only [BitVec.reduceToNat] at l u
    omega
  · simp only [BitVec.reduceToNat] at u
    unfold Window
    omega

theorem Sent.frequency (out : Sent w e sig q next tag i b j c) :
    NanoTime.mhz c.cpu.external = NanoTime.mhz b.cpu.external :=
  kept_rate out.ready.cpu.world out.frame

def changed (t : RetryLayout) (stamp : Fin 32) :=
  [0,1,2,6,t.counter.val,stamp.val]

structure Awaited (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (s : Addr) (t : RetryLayout) (stamp : Fin 32) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop extends ClockSpan w e sig q s i b j c where
  regs : KeepsRegs (changed t stamp) b.cpu.GPR c.cpu.GPR
  route : (c.cpu.RIP = t.hit ∧ c.nic.dev = q.phase.device) ∨
    (c.cpu.RIP = t.stop ∧ t.failure c.cpu.GPR)

theorem await_plan (ht : t.pinned) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b)
    (id : b.cpu.GPR[t.tag.val].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0)
    (cert : NicExec.GuardCert 22 (view b) (Started s t.header t.counter stamp (view b)))
    (keepId : t.tag.val ∉ changed t stamp) (keepSp : 4 ∉ changed t stamp) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Awaited w e sig q s t stamp i b) := by
  refine (clock_plan (sig := sig) (i := i) he h act hi cert (fun _ start => start.frame)).plan.bind ?_
  rintro k a ⟨pre,y,start,mt⟩
  have eq : a.cpu.GPR = y.regs := mt.regs
  have regs : KeepsRegs (changed t stamp) b.cpu.GPR a.cpu.GPR := by
    rw [eq]; exact start.regs
  have same : a.cpu.GPR[t.tag.val].setWidth 16 = q.id := by
    rw [regs t.tag.val t.tag.isLt keepId,id]
  have stack := (regs 4 (by decide) keepSp).trans sp
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by rw [pre.frequency lo]; exact nz
  refine (poll_plan (i := k) (sig := sig) ht he lo hi pre.ready pre.active
    (mt.pc.trans start.pc) same stack freq).weaken ?_
  intro j c out
  refine ⟨pre.trans out.toClockSpan,regs.trans (out.regs.mono ?_),out.route⟩
  simp [RetryLayout.changed,changed]

theorem await_status (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (act : q.Active b) (ip : b.cpu.RIP = 0x209c90)
    (id : b.cpu.GPR[3].setWidth 16 = q.id) (sp : (view b).regs[4] = s+24)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Awaited w e sig q s stsLayout 13 i b) :=
  await_plan (t := stsLayout) (stamp := 13) (.inr rfl) he lo hi h act id sp nz
    (status_clock (x := view b) ip sp lo hi nz) (by decide) (by decide)

end Kernel.Proofs.Direct.NicAdmin.Probe
