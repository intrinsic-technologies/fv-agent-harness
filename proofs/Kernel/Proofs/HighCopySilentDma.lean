import Kernel.Proofs.HighCopySilentCore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y a z : PlatformState} {k i j : Nat} {o : StepObs}
open scoped X86.Machine.Hardware
namespace Silent
open FlowCert

variable {op : Form} {pc : Addr} {s t u : BusCpu} {d : Effect}

def Reads (op : Form) (v : View) : Prop :=
  ∀ {l r}, Matches v l → Matches v r → Frame (fun p => ¬ Excluded p) l.ram r.ram →
    ∀ sample, op.eval r sample = op.eval l sample

omit [Kernel.Proofs.NetworkConfig] in
theorem Reads.transfer {v l : View} (h : Reads op v) (mt : Matches v l) : Reads op l :=
  fun a b fr => h (mt.trans a) (mt.trans b) fr

omit [Kernel.Proofs.NetworkConfig] in
theorem Reads.load {v : View} {code len bits dst am}
    (inside : Inside (fun p => ¬ Excluded p) (v.ea am len) (bits/8)) :
    Reads (NicAdmin.load code len bits dst am) v := by
  rintro ⟨p,g,f,m⟩ ⟨q,h,j,n⟩ ⟨hp,hg,hf,_⟩ ⟨hq,hh,hj,_⟩ fr _
  change p = v.pc at hp
  change g = v.regs at hg
  change f = v.flags at hf
  change q = v.pc at hq
  change h = v.regs at hh
  change j = v.flags at hj
  subst p g f q h j
  have read : memLoad n (v.ea am len) bits = memLoad m (v.ea am len) bits :=
    fr.load inside
  change Effect.mk _ (v.put dst ((memLoad n (v.ea am len) bits).setWidth 64)) _ .none =
    Effect.mk _ (v.put dst ((memLoad m (v.ea am len) bits).setWidth 64)) _ .none
  rw [read]

def Access (pc : Addr) (op : Form) (v : View) : Prop :=
  DmaSite pc op ∨ NicAdmin.LoadSite pc op ∧ Reads op v

omit [Kernel.Proofs.NetworkConfig] in
theorem Access.compiled {v : View} (site : Access pc op v) (guard : op.guard v) :
    Reads op v ∧ ∃ book : X86.State Unit → X86.State Unit, ∀ [Bindings] (s : BusCpu),
      CpuInput s → DmaBacked s.external.ram → s.RIP = pc → Matches v (project s) →
      ∀ sample, let eff := op.eval (project s) sample
        (DmaWrite eff.write ∨ eff.write = .none) ∧
        ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
          residue t = book (eraseBus s) ∧ Realizes s t eff := by
  rcases site with site | ⟨site,read⟩
  · refine ⟨?_,op.book,?_⟩
    · intro l r a b _ sample
      exact ((site.stable b guard).2 sample).trans ((site.stable a guard).2 sample).symm
    intro inst s cpu back ip mt sample
    obtain ⟨write,raw⟩ := site.checked s cpu back (ip.symm ▸ site.bytes)
      (site.stable mt guard).1 sample
    exact ⟨.inl write,raw⟩
  · refine ⟨read,record op.bytes.length .load (fun _ => false),?_⟩
    intro inst s cpu back ip mt sample
    obtain ⟨none,raw⟩ := site.checked s cpu back (ip.symm ▸ site.bytes)
      (site.stable mt guard).1 sample
    exact ⟨.inr none,raw⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem dmaTwin {alt : Uart.Bus}
    (raw : Realizes s t d) (other : Realizes {s with external := alt} u d)
    (book : residue t = residue u) (wr : DmaWrite d.write ∨ d.write = .none)
    (lm : s.external.ram = x.cpu.external) (rm : alt.ram = y.cpu.external)
    (log : s.external.storesRev = alt.storesRev)
    (out : s.external.writesRev = alt.writesRev) : Twin x y t u := by
  have logs (bus : Uart.Bus) : (d.write.bus bus).storesRev = d.write.journal.reverse ++ bus.storesRev ∧
      (d.write.bus bus).writesRev = bus.writesRev := by
    rcases wr with h | h
    · exact h.log _
    · rw [h]
      exact ⟨rfl,rfl⟩
  refine ⟨raw.full other book,?_,?_,?_⟩
  · rw [raw.bus,other.bus,(logs _).2,(logs _).2,out]
  · rw [raw.bus,other.bus,(logs _).1,(logs _).1,log]
  · rw [raw.bus,other.bus,Write.projection,Write.projection,lm,rm]
    exact Copy.write_byte _ _ _

theorem Access.good (site : Access pc op (view x)) (ready : Live.Ready w e x)
    (backed : DmaBacked x.cpu.external) (clear : ¬ Resume.Pending (raiseSignal (sig k) x))
    (ip : x.cpu.RIP = pc) (g : op.guard (view x)) : Good w e sig k x z o := by
  intro b rx y ctx pre
  refine ⟨?_,?_⟩
  · intro user
    rw [show x.cpu.CPL = 0 from ready.cpu.core.priv] at user
    contradiction
  intro t u left right
  apply ctx.splitFilter left right
  intro norm
  have same : CpuEq x y := norm.elim And.left And.left
  let a := raiseSignal (sig k) x
  let r := raiseSignal (sig k) y
  letI : Bindings := bindAt e a
  have cpu := (ready.raise (sig k)).cpu.cpuInput clear
  have lf := raised_fields (sig k) x
  have rf := raised_fields (sig k) y
  have lm : a.cpu.external = x.cpu.external := lf.2.2.2.2.1
  have rm : r.cpu.external = y.cpu.external := rf.2.2.2.2.1
  have frame : Frame (fun p => ¬ Excluded p) a.cpu.external r.cpu.external := by
    rw [lm,rm]
    exact fun p hp => (ctx.pair.ram.1 p hp).symm
  have supp : Frame Support a.cpu.external r.cpu.external := frame.mono support_public
  have back : DmaBacked r.cpu.external := by
    rw [rm]
    exact fun p hp => (ctx.pair.extra.backing p).mpr (backed p hp)
  let alt := (input (withRx e rx) r).external
  let s := {input e a with external := alt}
  have mt : Matches (view x) (view a) := by rw [view_raise]; exact .refl _
  have next : Matches (view x) (project s) :=
    mt.trans ⟨rfl,rfl,rfl,supp.mono fun _ hp => .inr (.inr hp)⟩
  obtain ⟨read,book,run⟩ := site.compiled g
  let sample := sampleAt (input e a) op.bytes.length a.tsc
  have atPc : a.cpu.RIP = pc := mt.pc.trans ip
  obtain ⟨wr,v,step,bk,raw⟩ := run (input e a) cpu (by change DmaBacked a.cpu.external; rw [lm]; exact backed) atPc mt sample
  have uniq := RunSecurity.bus_unique (show BusStep e a v from step) left
  subst v
  obtain ⟨_,v',step',bk',raw'⟩ := run s (cpu.alternate alt supp) back atPc next sample
  have eq : {a.cpu with external := r.cpu.external} = r.cpu := same.raise (sig k)
  have clock : a.tsc = r.tsc :=
    (lf.2.1.trans ctx.pair.clockL).trans (rf.2.1.trans ctx.pair.clockR).symm
  have actual : BusStep (withRx e rx) r v' := by
    unfold BusStep
    rw [← clock,← eq]
    exact step'
  have uniq' := RunSecurity.bus_unique actual right
  subst v'
  rw [read mt next frame sample] at raw'
  have twin := dmaTwin (x := x) (y := y) (alt := alt) raw raw' (bk.trans bk'.symm) wr lm rm rfl rfl
  refine ctx.twinAfter same left right twin ?_ (.inl ?_)
  · rw [raw.bus,Write.projection]
    change PrivateBacked (Write.ram _ a.cpu.external)
    rw [lm]
    exact pre.write _
  · exact (congrArg (fun q => q.Event_Blocked.NMI_BLOCKED) raw.fixed).trans
      (ready.raise (sig k)).cpu.free

theorem load (h : NicAdmin.LoadWitness w e sig pc op k x z o) (read : Reads op (view x)) :
    Good w e sig k x z o :=
  Access.good (z := z) (o := o) (.inr ⟨h.site,read⟩) h.before h.backed h.clear h.ip h.guard

end Silent
end Kernel.Proofs.Direct.RunIngress
