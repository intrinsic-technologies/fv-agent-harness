import Kernel.Proofs.IngressRunSchedule
import Kernel.Proofs.HighCertBook

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b c x y : PlatformState} {k : Nat} {o : StepObs} {t u : BusCpu}
  {pc p : Addr} {op : Form} {I : Invariant} {J : Strengthening}
  {D : Addr → Prop} {L : Addr → UInt8 → Prop} {z : View}

namespace Copy

def Agree (D : Addr → Prop) (x y : PlatformState) : Prop :=
  ∀ p, HighCert.Dma p → D p → Excluded p → peek x.cpu.external p = peek y.cpu.external p

omit [Kernel.Proofs.NetworkConfig] in
theorem support_dma (hp : HighCert.Support D p) (excluded : Excluded p) :
    HighCert.Dma p ∧ D p := by
  have bounds : 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1a00000 := by
    rcases excluded with ⟨h,lo,_⟩ | ⟨h,lo⟩ | ⟨lo,hi,_⟩
    · exact ⟨Nat.le_trans (by decide : 0x1208fd8 ≤ 0x1610000) lo,h.2⟩
    · exact ⟨lo,Nat.lt_trans h.2 (by decide)⟩
    · exact ⟨Nat.le_trans (by decide : 0x1208fd8 ≤ 0x1605000) lo,
        Nat.lt_trans hi (by decide)⟩
  rcases hp with ⟨(inp|ro|dma|modu),keep⟩ | high
  · exact (support_public p (.inr (.inr inp)) excluded).elim
  · exact (support_public p (.inl (.inr ro)) excluded).elim
  · exact ⟨dma,keep dma⟩
  · unfold HighCert.Modules at modu
    omega
  · omega

omit [Kernel.Proofs.NetworkConfig] in
theorem replay_byte {m n : Ram} (xs : MacLog.Batch) (before : RxPair.CpuByte x y m n p) :
    RxPair.CpuByte x y (MacLog.replay m xs) (MacLog.replay n xs) p := by
  induction xs generalizing m n with
  | nil => exact before
  | cons item xs ih =>
    apply ih (m := PhysicalMemory.write m item.1 item.2)
      (n := PhysicalMemory.write n item.1 item.2)
    unfold RxPair.CpuByte
    rw [peek_write,peek_write]
    split
    · exact .inl rfl
    · exact before

omit [Kernel.Proofs.NetworkConfig] in
theorem write_byte (d : Write) (x y : PlatformState) (p : Addr) :
    RxPair.CpuByte x y (d.ram x.cpu.external) (d.ram y.cpu.external) p := by
  cases d with
  | none => exact .inr ⟨rfl,rfl⟩
  | store a v =>
    have left := MacLog.Journal.store x.cpu.external a v
    have right := MacLog.Journal.store y.cpu.external a v
    unfold MacLog.Journal at left right
    simp only [Write.ram,left,right]
    exact replay_byte _ (.inr ⟨rfl,rfl⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem twin {s : BusCpu} {other : Uart.Bus} {eff : Effect}
    (h : Realizes s t eff) (j : Realizes {s with external := other} u eff)
    (r : residue t = residue u) (al : SlotModel.HighCert.Allowed s.external.ram eff.write)
    (lmem : s.external.ram = x.cpu.external) (rmem : other.ram = y.cpu.external)
    (log : s.external.storesRev = other.storesRev)
    (out : s.external.writesRev = other.writesRev) : Twin x y t u := by
  have wr := al.log s.external
  have wr' := al.log other
  refine ⟨h.full j r,?_,?_,?_⟩
  · rw [h.bus,j.bus,wr.2,wr'.2,out]
  · rw [h.bus,j.bus,wr.1,wr'.1,log]
  · rw [h.bus,j.bus,Write.projection,Write.projection,lmem,rmem]
    exact write_byte _ _ _

end Copy

theorem Pair.copySupport (h : Pair J w e rx sig b k x y)
    (read : Copy.Agree D x y) :
    Frame (HighCert.Support D) x.cpu.external y.cpu.external := by
  intro p hp
  by_cases excluded : Excluded p
  · obtain ⟨dma,selected⟩ := Copy.support_dma hp excluded
    exact (read p dma selected excluded).symm
  · exact (h.ram.1 p excluded).symm

theorem Pair.copyTrapTwin (h : Pair (Stage J) w e rx sig b k x y) (same : CpuEq x y)
    (wit : SlotModel.HighCert.TrapWitness D L w e sig k x c o z pc op)
    (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) : Twin x y t u := by
  let a := raiseSignal (sig k) x
  let d := raiseSignal (sig k) y
  letI : Bindings := bindAt e a
  have l := raised_fields (sig k) x
  have r := raised_fields (sig k) y
  have clock : a.tsc = d.tsc := (l.2.1.trans h.clockL).trans (r.2.1.trans h.clockR).symm
  have lm : a.cpu.external = x.cpu.external := l.2.2.2.2.1
  have rm : d.cpu.external = y.cpu.external := r.2.2.2.2.1
  have ready := wit.ready.raise (sig k)
  have cpu := ready.cpuInput wit.clear
  have mt : HighCert.Matches D z (view a) := by rw [view_raise]; exact wit.same
  obtain ⟨allowed,_,t',step,book,raw⟩ :=
    wit.site.checked a.tsc rfl (input e a) cpu ready.aperture ready.vmx wit.ip mt wit.guard
  have uniq : t' = t := RunSecurity.bus_unique (e := e) (a := a) step left
  subst t'
  let alt := (input (withRx e rx) d).external
  let s := {input e a with external := alt}
  have fr : Frame Support a.cpu.external d.cpu.external := by
    rw [lm,rm]
    exact fun p hp => (h.ram.1 p (support_public p hp)).symm
  have cpu' := SlotModel.HighCert.Input.alternate cpu alt fr
  have back : FlowCert.DmaBacked d.cpu.external := by
    rw [rm]
    intro p hp
    apply (h.extra.backing p).mpr
    exact wit.ready.aperture p hp
  have rel : HighCert.Matches D (view a) (project s) := by
    refine ⟨rfl,rfl,rfl,?_⟩
    change Frame (HighCert.Support D) a.cpu.external d.cpu.external
    rw [lm,rm]
    exact h.copySupport read
  obtain ⟨_,_,u',step',book',raw'⟩ :=
    wit.site.checked a.tsc rfl s cpu' back ready.vmx wit.ip (mt.trans rel) wit.guard
  have eq : {a.cpu with external := d.cpu.external} = d.cpu := same.raise (sig k)
  have actual : BusStep (withRx e rx) d u' := by
    unfold BusStep
    rw [← clock,← eq]
    exact step'
  have uniq' := RunSecurity.bus_unique actual right
  subst u'
  exact Copy.twin (other := alt) raw raw' (book.trans book'.symm) allowed lm rm rfl rfl

theorem Context.copyTrapEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (wit : SlotModel.HighCert.TrapWitness D L w e sig k x c o z pc op)
    (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  have twin := h.pair.copyTrapTwin same wit read left right
  obtain ⟨u',issue,_⟩ := wit.bus
  have eq := RunSecurity.bus_unique issue.uniform.1 left
  subst u'
  refine h.twinAfter same left right twin ?_ (.inl ?_)
  · rw [issue.ram,(raised_fields (sig k) x).2.2.2.2.1]
    exact pre.write _
  · have free := (wit.ready.raise (sig k)).free
    exact (congrArg (fun z => z.Event_Blocked.NMI_BLOCKED) issue.raw.fixed).trans free

theorem Context.copyEffects (h : Context I (Stage (Outside J)) w e rx sig b k x y)
    (same : CpuEq x y) (pre : PrivateBacked x.cpu.external)
    (wit : SlotModel.HighCert.Witness D L w e sig k x c o z pc op)
    (read : Copy.Agree D x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u :=
  h.copyTrapEffects same pre wit.trapWitness read left right

end Kernel.Proofs.Direct.RunIngress
