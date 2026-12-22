import Kernel.Proofs.PrepJoinStackSelect
import Kernel.Proofs.PrepTablesStage
import Kernel.Proofs.PrepCertStep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State} {cpu : RamState}

omit [Kernel.Proofs.NetworkConfig] in
theorem dataCore {inst : Bindings} (d : Seg.DataReg) (h : PrepRam.Core inst cpu) :
    PrepRam.Core inst (d.result cpu) := by
  have m := h.machine
  cases d <;>
    refine ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
      h.cs,h.priv,h.debug,?_,h.stack,h.root,h.tables⟩
  · intro b
    cases b
    · exact ⟨rfl,rfl⟩
    · exact h.seg true
  all_goals exact h.seg

theorem dataBoundary (d : Seg.DataReg) (h : PrepCert.Boundary e hw cpu) :
    PrepCert.Boundary e hw (d.result cpu) := by
  have q := h.run
  have atTime := fun p k => dataCore d (h.atTime p k)
  cases d <;> exact ⟨h.code,atTime,
    ⟨rfl,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,
      q.repeatClear,q.msr⟩,h.aet,h.masked,h.free,h.vmx,h.event⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem dataContext (d : Seg.DataReg) (c : PrepNmi.Context true cpu) :
    PrepNmi.Context true (d.result cpu) := by
  cases d <;> exact ⟨⟨c.tables.gdtr,c.tables.idtr,by simp,c.tables.ldtr,c.tables.installed⟩,
    c.backed,c.ss,c.vmx,c.nt,c.vm,c.rsp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem dataRole (d : Seg.DataReg) (eq : stablePart cpu = z) (role : d.ready z) :
    d.ready cpu := by
  rw [← eq] at role
  cases d <;> exact role

theorem dataIp (d : Seg.DataReg) (h : PrepCert.Boundary e hw cpu) (ip : cpu.RIP = d.pc) :
    (d.result cpu).RIP = BitVec.add d.pc 2#64 := by
  have next : (if !false && !cpu.Repeat_String_Operation && !cpu.«MSRLIST::In_Process» then
      BitVec.add cpu.RIP 2#64 else cpu.RIP) = BitVec.add d.pc 2#64 := by
    rw [show cpu.Repeat_String_Operation = false from h.run.repeatClear,
      show cpu.«MSRLIST::In_Process» = false from h.run.msr,ip]
    rfl
  cases d <;> exact next

def dataNext (d : Seg.DataReg) (s : GrubBoot.State) : GrubBoot.State :=
  ⟨d.result s.cpu,s.pci,s.index+1⟩

theorem dataReady (d : Seg.DataReg) (h : Ready w l orig e hw z s) (ip : s.cpu.RIP = d.pc) :
    Ready w l orig e hw (d.setNull z) (dataNext d s) := by
  have text : inText (d.result s.cpu).RIP := by
    rw [dataIp d h.boundary ip]
    cases d <;> unfold inText <;> decide
  have stable := congrArg d.setNull ((congrArg beforeFetch h.stable).trans h.fetch)
  have fetch := congrArg d.setNull h.fetch
  have returned := congrArg d.setNull h.returned
  have ctx := dataContext d h.ctx
  have hb := dataBoundary d h.boundary
  cases d <;> exact ⟨hb,ctx,⟨h.safe.ring,text,h.safe.ram⟩,stable,fetch,returned,
    h.vector,h.pci,h.upper,h.bank,h.df,h.flags⟩

theorem dataLoad (d : Seg.DataReg) (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = d.pc) (ax : s.cpu.GPR[0] = 0) (role : d.ready z) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw (d.setNull z) t ∧ t.cpu.RIP = BitVec.add d.pc 2#64 ∧
      t.cpu.GPR[0] = 0 ∧ Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply h.interruptible he (by unfold terminal; rw [ip]; cases d <;> decide)
  intro u hu same a clear
  letI := GrubBoot.bindings e hw u.pci u.index
  have r := hu.raise a
  have m : Matches (PrepCert.project s.cpu) (PrepCert.project (raised a u).cpu) := by
    change Matches _ (PrepCert.project (raiseCpuSignal a u.cpu))
    rw [PrepCert.project_raise]
    exact same
  have pc : (raised a u).cpu.RIP = d.pc := m.pc.trans ip
  have zero : (raised a u).cpu.GPR[0] = 0 := by
    rw [show (raised a u).cpu.GPR = s.cpu.GPR from m.regs]
    exact ax
  have step := d.retire (r.boundary.armed u.pci u.index clear) r.boundary.code pc
    (by rw [zero]; rfl) (dataRole d r.stable role)
  have live : terminal u = false := by
    unfold terminal
    rw [show u.cpu.RIP = d.pc from same.pc.trans ip]
    cases d <;> decide
  have log : NoPort u.cpu.traceEventsRev (dataNext d (raised a u)).cpu.traceEventsRev := by
    rw [← PrepPlan.raised_trace a u.cpu]
    cases d <;> exact .same
  have k := dataReady d r pc
  refine ⟨dataNext d (raised a u),PrepPlan.Move.noPort live step log.empty.1 log.empty.2,
    k.safe,k,dataIp d r.boundary pc,?_,?_⟩
  · cases d <;> exact zero
  · cases d <;> exact m.mem

def selected (e : PlatformEnv) (cpu : RamState) : X86.State Unit :=
  {startCpu e cpu with
    DS := mkNullSeg false
    ES := mkNullSeg false
    FS := mkNullSeg true
    GS := mkNullSeg true}

theorem dataSegments (he : EnvValid c6iMetalLayout e)
    (h : Ready w l orig e hw (startCpu e cpu) s)
    (ip : s.cpu.RIP = 0x2001e2) (ax : s.cpu.GPR[0] = 0) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Ready w l orig e hw (selected e cpu) t ∧ t.cpu.RIP = 0x2001ea ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply (dataLoad .ds he h ip ax ⟨rfl,rfl,rfl⟩).bind
  rintro _ ⟨hd,pd,zd,fd⟩
  apply (dataLoad .es he hd pd zd ⟨rfl,rfl,rfl⟩).bind
  rintro _ ⟨he',pe,ze,fe⟩
  apply (dataLoad .fs he he' pe ze ⟨rfl,rfl,rfl⟩).bind
  rintro _ ⟨hf,pf,zf,ff⟩
  apply (dataLoad .gs he hf pf zf ⟨rfl,rfl,rfl⟩).weaken
  rintro _ ⟨hg,pg,_,fg⟩
  exact ⟨hg,pg,fd.trans (fe.trans (ff.trans fg))⟩

theorem segments (i : PrepPlan.Inputs w e l hw cpu) :
    Stage e hw (PrepPlan.Safe w l cpu.external) (PrepPlan.initial cpu) (fun t =>
      Ready w l cpu.external e hw (selected e cpu) t ∧ t.cpu.RIP = 0x2001f8 ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) cpu.external t.cpu.external) := by
  have he : EnvValid c6iMetalLayout e := i.env
  have h := Ready.start i (PrepCert.Boundary.longEntry he i.long hw)
  have entry : cpu.RIP = 0x2001da := by
    obtain ⟨_,_,_,_,_,_,eq⟩ := i.long
    rw [eq]
    rfl
  apply (selectStack he h entry).bind
  rintro _ ⟨hs,ps,ax,fs⟩
  apply (dataSegments he hs ps ax).bind
  rintro u ⟨hu,pu,fu⟩
  refine (hu.issue he ip2001ea pu (hu.ctx.rsp rfl) (fun _ => ⟨?_,trivial⟩)).bind ?_
  · change inText (BitVec.add u.cpu.RIP 7#64)
    rw [pu]
    unfold inText
    decide
  rintro v ⟨hv,_,m⟩
  have pv : v.cpu.RIP = 0x2001f1 := by
    refine m.pc.trans ?_
    change BitVec.add u.cpu.RIP 7#64 = _
    rw [pu]
    rfl
  apply (PrepTables.lgdt_stage he hv pv).weaken
  rintro _ ⟨ht,pt,_,ft⟩
  exact ⟨ht,pt,fs.trans (fu.trans (m.mem.trans ft))⟩

end Kernel.Proofs.Direct.PrepJoin.Early
