import Kernel.Proofs.NicAdminTestPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c : PlatformState} {q : Probe} {pc next : Addr}

structure Read (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  regs : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR
  active : q.Active c
  done : c.nic.dev = q.phase.device
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem check_offset (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (cert : ∀ {x : View}, x.pc = pc+8 → x.regs[0].setWidth 16 = BitVec.ofNat 16 q.off →
      NicExec.GuardCert n x (fun y => y.pc = next ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (ReadCheck w e sig) (1+n) i b (Read w e sig q next i b) := by
  refine (offset_load (i := i) (sig := sig) site he h act ip done).bind (m := n) ?_
  rintro k a ⟨rd,dev,num⟩
  have path := NicExec.followGuard (sig := sig) (i := k) he rd.ready.toReady
    (cert (x := view a) rd.pc num)
  refine (path.history.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).weaken ?_
  rintro j c ⟨span,_,live,y,⟨atData,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1)
  obtain ⟨post,keep,hist⟩ := rd.active.quiet_span quiet
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  refine ⟨ready_quiet rd.ready live quiet boot,mt.pc.trans atData,?_,
    post,keep dev,rd.frame.trans fr,rd.silent.trans hist,rd.boot.trans (rd.active.bootSpan quiet)⟩
  change KeepsRegs [0,1] (view b).regs (view c).regs
  rw [mt.regs]
  refine (rd.regs.mono ?_).trans (regs.mono ?_)
  · change ∀ r ∈ [0], r ∈ [0,1]
    simp
  · simp

theorem finish_read {r : BitVec 3} {k : Nat} {a : PlatformState}
    (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (dest : (gprNumber 0 0 r).toNat ∈ [0,1]) (he : EnvValid c6iMetalLayout e)
    (pre : Read w e sig q pc i b k a) :
    Resume.PlanCost e sig (ReadCheck w e sig) 1 k a (fun j c =>
      Read w e sig q (pc+7) i b j c ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  refine (data_load (sig := sig) (i := k) site he pre.ready pre.active pre.pc pre.done).weaken ?_
  rintro j c ⟨rd,done,value⟩
  refine ⟨⟨rd.ready,rd.pc,pre.regs.trans (rd.regs.mono ?_),rd.active,done,
    pre.frame.trans rd.frame,pre.silent.trans rd.silent,pre.boot.trans rd.boot⟩,value⟩
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact dest

theorem status_read (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = 0x209cd0) (done : b.nic.dev = q.phase.device) (off : q.off = Ena.Reg.devSts) :
    Resume.PlanCost e sig (ReadCheck w e sig) 5 i b (fun j c =>
      Read w e sig q 0x209cea i b j c ∧
      c.cpu.GPR[1].setWidth 32 = (if q.phase.device.resetting then 9 else 1)) := by
  refine (check_offset (sig := sig) (i := i) (n := 3) (next := 0x209ce3)
    (q := q) ip209cd0 ?_ he h act ip done).bind (m := 1) ?_
  · intro x pc number
    rw [off] at number
    exact status_off pc number
  · intro k a pre
    refine (finish_read ip209ce3 (by decide) he pre).weaken ?_
    rintro j c ⟨rd,v⟩
    refine ⟨rd,?_⟩
    change c.cpu.GPR[1].setWidth 32 = BitVec.ofNat 32 q.value at v
    rw [v,value,NicBar.replyValue,off,ite_eq_right (by decide : Ena.Reg.devSts ≠ Ena.Reg.caps)]
    split <;> rfl

end Kernel.Proofs.Direct.NicAdmin.Probe
