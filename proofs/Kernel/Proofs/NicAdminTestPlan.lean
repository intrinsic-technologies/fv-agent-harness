import Kernel.Proofs.NicAdminPollTest
import Kernel.Proofs.NicAdminSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {a b c : PlatformState} {q : Probe} {next hit retry : Addr} {tag : Fin 32}

structure Compared (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  active : q.Active c
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c
  keep : b.nic.dev = q.phase.device → c.nic.dev = q.phase.device

theorem compare (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (cert : NicExec.GuardCert n (view b) (Branch next (view b))) :
    Resume.PlanCost e sig (ReadCheck w e sig) n i b (Compared w e sig q next i b) := by
  have path := NicExec.followGuard (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).weaken ?_
  rintro j c ⟨span,_,live,y,done,mt,fr⟩
  rw [done.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1)
  obtain ⟨post,keep,hist⟩ := act.quiet_span quiet
  have boot : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  exact ⟨ready_quiet h live quiet boot,mt.pc.trans done.pc,mt.regs.trans done.regs,
    post,fr,hist,act.bootSpan quiet,keep⟩

structure Tested (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (hit retry : Addr) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  route : (c.cpu.RIP = hit ∧ c.nic.dev = q.phase.device) ∨ c.cpu.RIP = retry
  regs : KeepsRegs [0] b.cpu.GPR c.cpu.GPR
  active : q.Active c
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem test_id {pc : Addr} (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (cert : ∀ {x : View}, x.pc = pc+8 → NicExec.GuardCert 2 x (Branch (route x tag hit retry) x))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (other : tag.val ≠ 0) (id : b.cpu.GPR[tag.val].setWidth 16 = q.id) :
    Resume.PlanCost e sig (ReadCheck w e sig) 3 i b (Tested w e sig q hit retry i b) := by
  refine (id_load (i := i) (sig := sig) site he h act ip).bind (m := 2) ?_
  rintro k a ⟨rd,matched⟩
  refine (compare (sig := sig) (i := k) he rd.ready rd.active (cert (x := view a) rd.pc)).weaken ?_
  intro j c cmp
  refine ⟨cmp.ready,?_,by rw [cmp.regs]; exact rd.regs,cmp.active,
    rd.frame.trans cmp.frame,rd.silent.trans cmp.silent,rd.boot.trans cmp.boot⟩
  have same : a.cpu.GPR[tag.val] = b.cpu.GPR[tag.val] :=
    rd.regs tag.val tag.isLt (show tag.val ∉ [0] by simp [other])
  have branch := cmp.pc
  unfold route view at branch
  dsimp only at branch
  rw [same,id] at branch
  split at branch
  · rename_i yes
    exact .inl ⟨branch,cmp.keep (matched yes)⟩
  · exact .inr branch

theorem caps_test (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x208d10) (id : b.cpu.GPR[15].setWidth 16 = q.id) :
    Resume.PlanCost e sig (ReadCheck w e sig) 3 i b (Tested w e sig q 0x208d42 0x208d1e i b) :=
  test_id (tag := 15) ip208d10 (fun ip => caps_id ip) he h act ip (by decide) id

theorem status_test (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x209ca0) (id : b.cpu.GPR[3].setWidth 16 = q.id) :
    Resume.PlanCost e sig (ReadCheck w e sig) 3 i b (Tested w e sig q 0x209cd0 0x209cad i b) :=
  test_id (tag := 3) ip209ca0 (fun ip => status_id ip) he h act ip (by decide) id

end Kernel.Proofs.Direct.NicAdmin.Probe
