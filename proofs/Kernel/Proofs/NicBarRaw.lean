import Kernel.Proofs.NicBarSites
import Kernel.Proofs.UcAccessBus

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def ptr (off : Nat) : Addr := BitVec.ofNat 64 (0xa8000000 + off)

def effect (next : Addr) (off : Nat) (src : Source) (x : View) : Effect :=
  ⟨next,x.regs,x.flags,.store (ptr off) (src.value x)⟩

variable {pc next b : Addr} {r : BitVec 5} {off : Nat} {src : Source} {s t : BusCpu}

theorem At.word (site : At pc next r b off src) : Word (ptr off) := by
  obtain ⟨_,_,_,_,w,_⟩ := site
  exact w

theorem At.text (site : At pc next r b off src) : inText pc := by
  obtain ⟨_,_,h,_⟩ := site
  exact h.bytes.1

theorem At.raw [Bindings] (site : At pc next r b off src) (cpu : CpuInput s)
    (root : s.CR3 = 0x1a00000) (boot : BootPT.Ready s.external.ram)
    (slots : UcWalk.Slots s.external.ram) (mem : Backed s.external.ram)
    (ip : s.RIP = pc) (base : (project s).reg r = b) :
    ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
      residue t = record (next.toNat - pc.toNat) .store (fun _ => false) (eraseBus s) ∧
      Realizes s t (effect next off src (project s)) := by
  obtain ⟨ext,am,cert,inc,w,ea⟩ := site
  have enc : Encoded s.RIP (encoding ext am src) := by rw [ip]; exact cert.bytes
  have guard : Word ((project s).ea am (encoding ext am src).length) := by
    rw [ea _ base]
    exact w
  obtain ⟨t,step,book,h⟩ := cert.checked s cpu root boot slots mem enc guard
  have bound := cert.bytes.2.1
  have len : next.toNat - pc.toNat = (encoding ext am src).length := by
    rw [← inc,addr_sum _ _ (by omega)]
    omega
  refine ⟨t,step,by rw [len]; exact book,?_⟩
  have addr : (project s).pc = pc := ip
  simp only [operation,addr,inc,ea _ base] at h
  exact h

theorem At.bus (site : At pc next r b off src)
    (h : Realizes s t (effect next off src (project s))) :
    t.external = {s.external with
      ram := store s.external.ram off (src.value (project s))
      storesRev := (BusMemory.entries (ptr off) (src.value (project s))).reverse ++
        s.external.storesRev} :=
  h.bus.trans (UcWalk.bar_store _ (ptr off) (src.value (project s)) site.word.hi)

theorem Source.alternate (src : Source) (s : BusCpu) (other : Uart.Bus) :
    src.value (project {s with external := other}) = src.value (project s) := by
  cases src <;> rfl

theorem effect_alternate (src : Source) (s : BusCpu) (other : Uart.Bus) :
    effect next off src (project {s with external := other}) = effect next off src (project s) := by
  unfold effect
  rw [src.alternate]
  rfl

end Kernel.Proofs.Direct.NicBar
