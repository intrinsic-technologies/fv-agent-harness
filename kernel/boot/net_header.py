"""Emit a data-only ENA profile. The checked-in input is synthetic, never deploy it."""
import ipaddress
import json
import re
import sys
from pathlib import Path


def mac(value):
    if not re.fullmatch(r"(?:[0-9a-fA-F]{2}:){5}[0-9a-fA-F]{2}", value):
        raise ValueError("expected six MAC octets")
    data = bytes.fromhex(value.replace(":", ""))
    if not any(data) or data[0] & 1:
        raise ValueError("expected a nonzero unicast MAC")
    return "{ " + ", ".join(f"0x{x:02x}" for x in data) + " }"


def header(data):
    profile = data["profile"]
    if profile not in ("synthetic", "reserved"):
        raise ValueError("unknown network profile")
    if "guest_mac" in data:
        raise ValueError("the guest MAC comes from the ENA device at boot")
    router = mac(data["router_mac"])
    local = ipaddress.IPv4Address(data["guest_ip"])
    dest = ipaddress.IPv4Address(data["provider_ip"])
    if not any(local in ipaddress.IPv4Network(net) for net in
               ("10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16")):
        raise ValueError("expected a private guest IPv4 address")
    # This address is qualified outside the guest. The next hop is the
    # local router. No runtime address discovery or name resolution.
    if profile == "synthetic":
        if dest not in ipaddress.IPv4Network("203.0.113.0/24"):
            raise ValueError("use TEST-NET-3 for the synthetic provider")
    elif not dest.is_global or dest.is_multicast:
        raise ValueError("expected a public unicast provider address")
    port = data["provider_port"]
    if type(port) is not int or port != 443:
        raise ValueError("expected TCP port 443")
    return f"""/* Generated {profile.upper()} ENA profile. */
#define METAL_ROUTER_MAC {router}
#define METAL_GUEST_IP 0x{int(local):08x}u
#define METAL_PROVIDER_IP 0x{int(dest):08x}u
#define METAL_PROVIDER_PORT {port}u
"""


if __name__ == "__main__":
    print(header(json.loads(Path(sys.argv[1]).read_text())), end="")
