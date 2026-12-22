import Kernel.Proofs.NicAdminPollEntry
import Kernel.Proofs.NicAdminPollRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {q : Probe} {s next : Addr} {t : RetryLayout}
  {stamp tag : Fin 32} {rs : List Nat}

def OutsideClock (w : InitialWorld) (s p : Addr) := Kept w p ∧ ¬ Window s.toNat 24 p

structure Exchange (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (s : Addr) (rs : List Nat) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  active : q.Active c
  regs : KeepsRegs rs b.cpu.GPR c.cpu.GPR
  frame : Frame (OutsideClock w s) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem Exchange.awaited (sent : Sent w e sig q next tag i b k a)
    (result : Awaited w e sig q s t stamp k a j c)
    (early : ∀ r ∈ [0,1,2,tag.val], r ∈ rs)
    (late : ∀ r ∈ changed t stamp, r ∈ rs) :
    Exchange w e sig q s rs i b j c := by
  refine ⟨result.ready,result.active,(sent.regs.mono early).trans (result.regs.mono late),?_,
    sent.silent.trans result.silent,sent.boot.trans result.boot⟩
  exact (sent.frame.mono (fun _ hp => hp.1)).trans
    (result.frame.mono fun _ hp => ⟨hp.1.1.1,hp.2⟩)

theorem Exchange.read (pre : Exchange w e sig q s rs i b k a)
    (done : Read w e sig q next k a j c) (regs : ∀ r ∈ [0,1], r ∈ rs) :
    Exchange w e sig q s rs i b j c :=
  ⟨done.ready,done.active,pre.regs.trans (done.regs.mono regs),
    pre.frame.trans (done.frame.mono fun _ hp => hp.1.1.1),pre.silent.trans done.silent,pre.boot.trans done.boot⟩

theorem Exchange.branch (pre : Exchange w e sig q s rs i b k a)
    (done : Compared w e sig q next k a j c) : Exchange w e sig q s rs i b j c :=
  ⟨done.ready,done.active,by rw [done.regs]; exact pre.regs,
    pre.frame.trans (done.frame.mono fun _ hp => hp.1.1.1),pre.silent.trans done.silent,pre.boot.trans done.boot⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Active.pending_empty (act : q.Active b) : b.nic.dev.ctrl.txPending = [] := by
  rcases act.poll.state with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq]; rfl
  · rw [eq]; cases q.phase <;> rfl

abbrev Caps (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) :=
  Exchange w e sig (requestCaps b.cpu.external) 0x123fe78 [0,1,2,3,6,12,15] i b j c ∧
    ((c.cpu.RIP = 0x208d66 ∧ c.nic.dev = {}) ∨ c.cpu.RIP = 0x208ed0)

abbrev Status (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : ResetPhase) (s : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) :=
  Exchange w e sig (requestStatus r b.cpu.external) s [0,1,2,3,6,13,14] i b j c ∧
    c.cpu.RIP = 0x209cea ∧
    ((c.cpu.GPR[1].setWidth 32 = (if r.device.resetting then 9 else 1) ∧ c.nic.dev = r.device) ∨
      c.cpu.GPR[1] = 0xffffffff)

theorem probe_status (r : ResetPhase) (he : EnvValid c6iMetalLayout e)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat+24 ≤ 0x123fff8)
    (h : NicBar.Ready w e b) (idle : b.nic.dev = r.device)
    (ip : b.cpu.RIP = 0x209c60) (sp : (view b).regs[4] = s+24)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (Status w e sig r s i b) := by
  refine (send_status (sig := sig) (i := i) r he h idle ip ptr).plan.bind ?_
  intro k a sent
  have stack := (sent.regs 4 (by decide) (by decide)).trans sp
  refine (await_status (sig := sig) (i := k) he lo hi sent.ready sent.active sent.pc sent.id stack
    (by rw [sent.frequency]; exact nz)).bind ?_
  intro j c out
  have pre := Exchange.awaited (rs := [0,1,2,3,6,13,14]) sent out
    (by simp; decide) (by simp [changed,stsLayout]; decide)
  rcases out.route with ⟨hit,done⟩|⟨stop,dead⟩
  · refine (status_read (sig := sig) (i := j) he out.ready out.active hit done rfl).plan.weaken ?_
    rintro l d ⟨rd,val⟩
    exact ⟨pre.read rd (by simp),rd.pc,.inl ⟨val,rd.done⟩⟩
  · exact .here ⟨pre,stop,.inr (dead rfl)⟩

end Kernel.Proofs.Direct.NicAdmin.Probe
