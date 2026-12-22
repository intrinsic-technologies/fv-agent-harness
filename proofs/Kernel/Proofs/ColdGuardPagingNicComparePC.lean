import Kernel.Proofs.ColdGuardPagingNicSamplePC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b : PlatformState} {q : Probe} {next hit retry : Addr} {tag : Fin 32}

theorem comparePC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (act : q.Active b) (cert : PC.Guard n (view b)
      (LoaderBoundary.KeepsDirection (view b) (Branch next (view b)))) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) n i b
      (fun j c => StringStep b c ∧ Compared w e sig q next i b j c) := by
  have path := StringStep.guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,second,live,y,done,mt,fr⟩
  rw [done.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨post,keep,hist⟩ := act.quiet_span quiet
  have boot : Frame BootPT.area b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  exact ⟨second,ready_quiet h live quiet boot,mt.pc.trans done.pc,mt.regs.trans done.regs,
    post,fr,hist,act.bootSpan quiet,keep⟩

theorem test_idPC {pc : Addr} (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (cert : ∀ {x : View}, x.pc = pc+8 → PC.Guard 2 x
      (LoaderBoundary.KeepsDirection x (Branch (route x tag hit retry) x)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (other : tag.val ≠ 0) (id : b.cpu.GPR[tag.val].setWidth 16 = q.id) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ Tested w e sig q hit retry i b j c) := by
  refine (id_loadPC (i := i) (sig := sig) site he h act ip no).bind (m := 2) ?_
  rintro k a ⟨first,rd,matched⟩
  refine (comparePC (sig := sig) (i := k) he rd.ready rd.active (cert (x := view a) rd.pc)).weaken ?_
  rintro j c ⟨second,cmp⟩
  refine ⟨first.trans second,cmp.ready,?_,by rw [cmp.regs]; exact rd.regs,cmp.active,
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

variable {pc : Addr}

theorem check_offsetPC (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (cert : ∀ {x : View}, x.pc = pc+8 → x.regs[0].setWidth 16 = BitVec.ofNat 16 q.off →
      PC.Guard n x (LoaderBoundary.KeepsDirection x
        (fun y => y.pc = next ∧ KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) (1+n) i b
      (fun j c => StringStep b c ∧ Read w e sig q next i b j c) := by
  refine (offset_loadPC (i := i) (sig := sig) site he h act ip no done).bind (m := n) ?_
  rintro k a ⟨first,rd,dev,num⟩
  have path := StringStep.guarded (sig := sig) (i := k) he rd.ready.toReady
    (cert (x := view a) rd.pc num)
  refine (path.history.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,second,live,y,⟨atData,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨post,keep,hist⟩ := rd.active.quiet_span quiet
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable h.cpu.world (Direct.Inputs.tables hp)
  refine ⟨first.trans second,ready_quiet rd.ready live quiet boot,mt.pc.trans atData,?_,
    post,keep dev,rd.frame.trans fr,rd.silent.trans hist,rd.boot.trans (rd.active.bootSpan quiet)⟩
  change KeepsRegs [0,1] (view b).regs (view c).regs
  rw [mt.regs]
  refine (rd.regs.mono ?_).trans (regs.mono ?_)
  · change ∀ r ∈ [0], r ∈ [0,1]
    simp
  · simp

theorem finish_readPC {r : BitVec 3} {k : Nat} {a : PlatformState}
    (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (dest : (gprNumber 0 0 r).toNat ∈ [0,1]) (he : EnvValid c6iMetalLayout e)
    (pre : Read w e sig q pc i b k a) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 1 k a (fun j c =>
      StringStep a c ∧ Read w e sig q (pc+7) i b j c ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  refine (data_loadPC (sig := sig) (i := k) site he pre.ready pre.active pre.pc no pre.done).weaken ?_
  rintro j c ⟨fields,rd,done,value⟩
  refine ⟨fields,⟨rd.ready,rd.pc,pre.regs.trans (rd.regs.mono ?_),rd.active,done,
    pre.frame.trans rd.frame,pre.silent.trans rd.silent,pre.boot.trans rd.boot⟩,value⟩
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact dest

end Kernel.Proofs.Direct.NicAdmin.Probe
