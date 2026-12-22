import Kernel.Proofs.PrepJoinEarlyMemory
import Kernel.Proofs.PrepJoinRestore
import Kernel.Proofs.PrepJoinStage
import Kernel.Proofs.PrepCertSafety
import Kernel.Proofs.PrepRamMov
import Kernel.Proofs.PrepRamEncoded
import Kernel.Proofs.PrepRamBacking
import Kernel.Proofs.PrepNmiEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.GrubBoot
open PrepCert (erase)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Ready (w : InitialWorld) (l : Loader) (orig : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (s : GrubBoot.State) : Prop where
  boundary : PrepCert.Boundary e hw s.cpu
  ctx : PrepNmi.Context true s.cpu
  safe : PrepPlan.Safe w l orig s
  stable : stablePart s.cpu = z
  fetch : beforeFetch z = z
  returned : afterReturn z = z
  vector : VectorBound s.cpu
  pci : s.pci = {}
  upper : ∀ i : Fin 32, 16 ≤ i.val → s.cpu.GPR[i] = 0
  bank : Backed s.cpu.external ⟨0x100000,0x3ff00000⟩
  df : DirectionFlagClear s.cpu.RFLAGS
  flags : clearDirectionFlag (clearStatusFlags s.cpu.RFLAGS) = 2

def Run (pc : Addr) (op : Form) : Prop :=
  ∀ [Bindings] (s : X86.State Ram), PrepCert.CpuInput s →
    s.VMX_Operation_Mode = .Outside_VMX_Operation →
    Backed s.external ⟨0x100000,0x3ff00000⟩ → s.RIP = pc → op.guard (PrepCert.project s) →
    ∃ (t : X86.State Ram) (q : Sample), X86.Machine.step s = some (.next t) ∧
      residue t = op.book (erase s) ∧ PrepCert.Realizes s t (op.eval (PrepCert.project s) q)

structure Site (pc : Addr) (op : Form) : Prop where
  run : Run pc op
  running : pc ≠ 0x208000 ∧ pc ≠ 0x2074a0
  book : ∃ n use f, op.book = record n use f
  upper : ∀ (x : View) (q : Sample) (i : Fin 32), 16 ≤ i.val → (op.eval x q).regs[i] = x.regs[i]
  rsp : ∀ (x : View) (q : Sample), (op.eval x q).regs[4] = x.regs[4]
  localOp : ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ q, op.eval y q = op.eval x q
  df : ∀ (x : View) (q : Sample), dfBit (op.eval x q).flags = dfBit x.flags

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s t : GrubBoot.State} {pc : Addr} {op : Form} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem Site.ofPrep (site : PrepCert.Site pc op)
    (rsp : ∀ (x : View) (q : Sample), (op.eval x q).regs[4] = x.regs[4])
    (localOp : ∀ {x y}, Matches x y → op.guard x → op.guard y ∧ ∀ q, op.eval y q = op.eval x q) :
    Site pc op := by
  refine ⟨?_,site.running,site.book,site.upper,rsp,localOp,site.df⟩
  intro inst cpu input vmx _ ip guard
  obtain ⟨_,out,step,book,act⟩ := site.checked 0 cpu input vmx (ip.symm ▸ site.bytes) guard
  exact ⟨out,PrepCert.sampleAt cpu op.bytes.length 0,step,book,act⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Site.active (site : Site pc op) (ip : s.cpu.RIP = pc) : terminal s = false := by
  cases h : terminal s with
  | false => rfl
  | true =>
    rcases PrepPlan.terminal_iff.mp h with hi | hi
    · exact (site.running.1 (ip.symm.trans hi)).elim
    · exact (site.running.2 (ip.symm.trans hi)).elim

def startCpu (e : PlatformEnv) (cpu : X86.State Ram) :=
  stablePart (longCpu e cpu cpu.external)

omit [Kernel.Proofs.NetworkConfig] in
private theorem longDirection (v : Addr) : DirectionFlagClear (longFlags v) := by
  change ((v &&& 0x8d5#64) ||| 2#64).extractLsb' 10 1 = 0
  bv_kernel

omit [Kernel.Proofs.NetworkConfig] in
private theorem longMask (v : Addr) :
    clearDirectionFlag (clearStatusFlags (longFlags v)) = 2 := by
  change clearDirectionFlag (clearStatusFlags ((v &&& 0x8d5#64) ||| 2#64)) = 2
  unfold clearDirectionFlag clearStatusFlags
  bv_kernel

theorem Ready.start {cpu : X86.State Ram} (h : PrepPlan.Inputs w e l hw cpu)
    (hb : PrepCert.Boundary e hw cpu) :
    Ready w l cpu.external e hw (startCpu e cpu) (PrepPlan.initial cpu) := by
  have boot : ∃ m, cpu = longCpu e cpu m := by
    obtain ⟨_,_,_,_,_,_,eq⟩ := h.long
    exact ⟨_,eq⟩
  obtain ⟨m,eq⟩ := boot
  refine ⟨hb,PrepNmi.Context.longEntry h.long,h.safe,?_,rfl,rfl,?_,rfl,?_,
    (PrepRam.long_backing h.long).1,?_,?_⟩
  · have same : cpu.external = m := congrArg (·.external) eq
    change stablePart cpu = stablePart (longCpu e cpu cpu.external)
    rw [same]
    exact congrArg (fun a : X86.State Ram => stablePart a) eq
  · change VectorBound cpu
    rw [eq]
    change (0 : Int) ≤ 0 ∧ (0 : Int) < 256
    decide
  · intro i hi
    change cpu.GPR[i.val] = 0
    rw [eq]
    simp only [longCpu,GrubBoot.longGpr,Vector.getElem_ofFn,ite_eq_right (show i.val ≠ 4 by omega),
      ite_eq_right (Nat.not_lt.mpr hi)]
  · change DirectionFlagClear cpu.RFLAGS
    rw [eq]
    exact longDirection cpu.RFLAGS
  · change clearDirectionFlag (clearStatusFlags cpu.RFLAGS) = 2
    rw [eq]
    exact longMask cpu.RFLAGS

def raised (a : Option AsyncSignal) (s : GrubBoot.State) :=
  {s with cpu := raiseCpuSignal a s.cpu}

theorem Ready.raise (h : Ready w l orig e hw z s) (a : Option AsyncSignal) :
    Ready w l orig e hw z (raised a s) := by
  refine ⟨h.boundary.raise a,h.ctx.raise a,?_,raised_state h.stable a,h.fetch,h.returned,
    h.vector.raise a,h.pci,?_,?_,?_,?_⟩
  · rcases a with _ | (_ | _) <;> exact ⟨h.safe.ring,h.safe.text,h.safe.ram⟩
  · rcases a with _ | (_ | _) <;> exact h.upper
  · rcases a with _ | (_ | _) <;> exact h.bank
  · rcases a with _ | (_ | _) <;> exact h.df
  · rcases a with _ | (_ | _) <;> exact h.flags

theorem Ready.resume (h : Ready w l orig e hw z s) (r : PrepNmi.Restored true s t)
    (hb : PrepCert.Boundary e hw t.cpu) (ctx : PrepNmi.Context true t.cpu)
    (hs : PrepPlan.Safe w l orig t) : Ready w l orig e hw z t := by
  refine ⟨hb,ctx,hs,restored_state r h.stable h.returned,h.fetch,h.returned,
    resumed_vector r.exactCpu h.vector,r.pci.trans h.pci,?_,backed_resume h.bank ctx.backed r.frame,?_,?_⟩
  · rw [r.gpr]
    exact h.upper
  · rw [r.flags]
    exact h.df
  · rw [r.flags]
    exact h.flags

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.resume (m : Matches x (PrepCert.project s.cpu))
    (r : PrepNmi.Restored true s t) : Matches x (PrepCert.project t.cpu) :=
  m.trans ⟨r.ip,r.gpr,r.flags,r.frame⟩

theorem Allowed.preserve {d : Write} {m : Ram} (h : Allowed d)
    (pre : PrefixRamPreserved pin w l orig m) : PrefixRamPreserved pin w l orig (d.ram m) := by
  constructor
  · intro p hd hs
    exact (h.frame m p fun hit => hd hit.declared).trans (pre.1 p hd hs)
  · intro p hd hs
    change peek _ _ = _ ∨ peek _ _ = _
    rw [h.frame m p fun hit => hd hit.declared]
    exact pre.2 p hd hs

theorem Ready.advance (h : Ready w l orig e hw z s) (site : Site pc op) (q : Sample)
    (pci : t.pci = s.pci) (book : residue t.cpu = op.book (erase s.cpu))
    (rt : PrepCert.Realizes s.cpu t.cpu (op.eval (PrepCert.project s.cpu) q))
    (text : inText (op.eval (PrepCert.project s.cpu) q).pc)
    (ok : Allowed (op.eval (PrepCert.project s.cpu) q).write) :
    Ready w l orig e hw z t := by
  obtain ⟨n,use,f,eq⟩ := site.book
  rw [eq] at book
  refine ⟨h.boundary.advance rt.fixed ?_ ?_,h.ctx.transfer rt.fixed ?_ ?_ ?_,
    ⟨Eq.trans (congrArg (·.CPL) rt.fixed) h.safe.ring,rt.pc.symm ▸ text,?_⟩,
    record_state h.stable book h.fetch,h.fetch,h.returned,record_vector h.vector book,
    pci.trans h.pci,?_,?_,?_,Eq.trans (congrArg (·.RFLAGS) rt.fixed) h.flags⟩
  · rw [rt.ram]
    exact h.boundary.code.frame (ok.code _)
  · rw [rt.ram]
    exact ok.pages _
  · rw [rt.ram]
    exact ok.tables _
  · rw [rt.ram]
    exact ok.stack _
  · intro _
    change t.cpu.GPR[4] = _
    rw [rt.regs,site.rsp]
    exact h.ctx.rsp rfl
  · rw [rt.ram]
    exact ok.preserve h.safe.ram
  · intro i hi
    rw [rt.regs,site.upper _ _ _ hi]
    exact h.upper _ hi
  · rw [rt.ram]
    exact backed_write h.bank _
  · unfold DirectionFlagClear
    rw [rt.flags,site.df]
    exact h.df

private theorem stepInput (h : Ready w l orig e hw z s) (clear : s.cpu.Current_Event ≠ .NMI_Event) :
    letI := GrubBoot.bindings e hw s.pci s.index
    PrepCert.CpuInput s.cpu := by
  letI := GrubBoot.bindings e hw s.pci s.index
  have armed := h.boundary.armed s.pci s.index clear
  refine ⟨armed,h.boundary.code.codeImage,fun hc => PrepRam.encodedAt h.boundary.code hc,rfl,?_,?_,
    PrepRam.High.mov_m8_r8_step s.cpu armed⟩
  · intro a n rd
    exact ⟨rd.1,rd.2.1,rd.2.2.1⟩
  · intro a n wr
    refine ⟨wr.1.1,⟨wr.1.2.1,wr.1.2.2.1⟩,?_⟩
    change Apart BootPT.used a n
    exact ⟨wr.2.1,fun p hp => wr.2.2 p (.inr (.inl hp))⟩

theorem Ready.retire (h : Ready w l orig e hw z s) (m : Matches x (PrepCert.project s.cpu))
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (next : ∀ q, inText (op.eval x q).pc ∧ Allowed (op.eval x q).write)
    (a : Option AsyncSignal) (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) :
    ∃ t, PrepPlan.Move e hw a s t ∧ Ready w l orig e hw z t ∧
      ∃ q, Matches ((op.eval x q).apply x) (PrepCert.project t.cpu) := by
  letI := GrubBoot.bindings e hw s.pci s.index
  have ha := h.raise a
  have hm : Matches x (PrepCert.project (raised a s).cpu) := by
    change Matches x (PrepCert.project (raiseCpuSignal a s.cpu))
    rw [PrepCert.project_raise]
    exact m
  obtain ⟨guard,same⟩ := site.localOp hm g
  obtain ⟨cpu,q,step,book,rt⟩ := site.run _ (stepInput ha clear) ha.boundary.vmx ha.bank
    (hm.pc.trans ip) guard
  let t : GrubBoot.State := ⟨cpu,s.pci,s.index+1⟩
  have log : NoPort s.cpu.traceEventsRev t.cpu.traceEventsRev := by
    rw [← PrepPlan.raised_trace a s.cpu]
    exact rt.port
  have permitted := next q
  rw [← same q] at permitted
  refine ⟨t,PrepPlan.Move.noPort (site.active (m.pc.trans ip)) step log.empty.1 log.empty.2,
    ha.advance site q rfl book rt permitted.1 permitted.2,q,?_⟩
  change Matches _ (PrepCert.project cpu)
  rw [rt.result,same q]
  exact hm.apply _

end Kernel.Proofs.Direct.PrepJoin.Early
